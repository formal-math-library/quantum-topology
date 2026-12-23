import Canon.Lemmas.Surface.TypeCompact
import Canon.Sutured.Closure

/-!
# Closures are glued in two steps

A closure of a sutured manifold is recorded by the maps of its two pieces to the closed manifold.
So it is the quotient of the pieces by the two gluings of the source: first the annuli are glued,
then the top surface is identified with the bottom surface by a homeomorphism.

## Main definitions and results

* `Sutured.SuturedManifold.Closure.Preclosure`: the pieces, glued along the annuli.
* `Sutured.SuturedManifold.Closure.existsUnique_homeomorph_preclosure`
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.SuturedManifold.Closure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
  {γ : SuturedManifold o} {oY : Manifold.Orientation I Y} {g : ℕ} (C : γ.Closure oY g)

/-- The annuli `[-1, 1] × ∂T` are glued to the annuli of `γ`. -/
inductive AnnulusGlued : M ⊕ (Icc (-1 : ℝ) 1 × C.T) → M ⊕ (Icc (-1 : ℝ) 1 × C.T) → Prop
  | glued (i : Fin γ.numAnnuli) (z : Circle) (t : Icc (-1 : ℝ) 1) :
    AnnulusGlued (.inl (γ.collar i (z, (t : ℝ)))) (.inr (t, C.edge i z))

/-- The manifold `M` with the product `[-1, 1] × T` glued to it along the annuli. -/
def Preclosure : Type _ :=
  Quot C.AnnulusGlued

instance : TopologicalSpace C.Preclosure :=
  inferInstanceAs (TopologicalSpace (Quot C.AnnulusGlued))

/-- The map of `M` to the glued space. -/
def ofM (x : M) : C.Preclosure :=
  Quot.mk _ (.inl x)

/-- The map of the product to the glued space. -/
def ofT (p : Icc (-1 : ℝ) 1 × C.T) : C.Preclosure :=
  Quot.mk _ (.inr p)

/-- The top surface `R₊ ∪ {1} × T`. -/
def top : Set C.Preclosure :=
  C.ofM '' γ.rPlus ∪ C.ofT '' {p | (p.1 : ℝ) = 1}

/-- The bottom surface `R₋ ∪ {-1} × T`. -/
def bottom : Set C.Preclosure :=
  C.ofM '' γ.rMinus ∪ C.ofT '' {p | (p.1 : ℝ) = -1}

/-- The map of the glued space to the closed manifold. -/
def ofPreclosure : C(C.Preclosure, Y) where
  toFun := Quot.lift (Sum.elim C.inclM C.inclT) fun _ _ ⟨i, z, t⟩ => (C.glue i z t).symm
  continuous_toFun := continuous_quot_lift _ (C.inclM.continuous.sumElim C.inclT.continuous)

/-- The points of the pieces in the part `A` of `M` or at the height `s`. -/
private def level (A : Set M) (s : ℝ) : Set (M ⊕ (Icc (-1 : ℝ) 1 × C.T)) :=
  Sum.inl '' A ∪ Sum.inr '' {p | (p.1 : ℝ) = s}

/-- If points off a level have one image only when they are equal or glued along an annulus, then the
map of the glued space is injective there. -/
private theorem mk_eq_of_notMem_level {A : Set M} {s : ℝ} (hM : InjOn C.inclM Aᶜ)
    (hT : InjOn C.inclT {p | (p.1 : ℝ) ≠ s})
    (hMT : ∀ x ∉ A, ∀ t : Icc (-1 : ℝ) 1, (t : ℝ) ≠ s → ∀ y, C.inclM x = C.inclT (t, y) →
      ∃ i z, y = C.edge i z ∧ x = γ.collar i (z, (t : ℝ)))
    {a b : M ⊕ (Icc (-1 : ℝ) 1 × C.T)} (ha : a ∉ C.level A s) (hb : b ∉ C.level A s)
    (h : Sum.elim C.inclM C.inclT a = Sum.elim C.inclM C.inclT b) :
    Quot.mk C.AnnulusGlued a = Quot.mk _ b := by
  rcases a with x | ⟨t, y⟩ <;> rcases b with x' | ⟨t', y'⟩ <;>
    simp only [level, mem_union, mem_image, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false,
      exists_false, or_false, false_or, exists_eq_right] at ha hb
  · exact congrArg _ (congrArg Sum.inl (hM ha hb h))
  · obtain ⟨i, z, rfl, rfl⟩ := hMT x ha t' hb y' h
    exact Quot.sound ⟨i, z, t'⟩
  · obtain ⟨i, z, rfl, rfl⟩ := hMT x' hb t ha y h.symm
    exact (Quot.sound ⟨i, z, t⟩).symm
  · exact congrArg _ (congrArg Sum.inr (hT ha hb h))

/-- **Closures are glued as in the source.** There is exactly one homeomorphism `h` of the top
surface with the bottom surface for which the closed manifold is the space got by identifying them
by `h`. -/
theorem existsUnique_homeomorph_preclosure [T2Space Y] :
    ∃! h : C.top ≃ₜ C.bottom,
      ∃ Φ : Quot (fun p q : C.Preclosure => ∃ x : C.top, x = p ∧ h x = q) ≃ₜ Y,
        (∀ x, Φ (Quot.mk _ (C.ofM x)) = C.inclM x) ∧
          ∀ p, Φ (Quot.mk _ (C.ofT p)) = C.inclT p := by
  have := C.isOfType.compactSpace
  have : CompactSpace C.Preclosure := Quot.compactSpace
  let f := C.ofPreclosure
  let A := C.level γ.rPlus 1
  let B := C.level γ.rMinus (-1)
  have hAB : Disjoint A B := by
    rw [disjoint_left]
    rintro _ (⟨x, hx, rfl⟩ | ⟨p, hp : (p.1 : ℝ) = 1, rfl⟩)
      (⟨x', hx', h⟩ | ⟨p', hp' : (p'.1 : ℝ) = -1, h⟩)
    · exact disjoint_left.1 γ.disjoint_rPlus_rMinus hx (Sum.inl_injective h ▸ hx')
    · cases h
    · cases h
    · obtain rfl := Sum.inr_injective h
      norm_num [hp] at hp'
  have hplus {a b} (ha : a ∉ B) (hb : b ∉ B) (h : f (Quot.mk _ a) = f (Quot.mk _ b)) :=
    C.mk_eq_of_notMem_level C.injOn_inclM_plus C.injOn_inclT_plus C.meet_plus ha hb h
  have hminus {a b} (ha : a ∉ A) (hb : b ∉ A) (h : f (Quot.mk _ a) = f (Quot.mk _ b)) :=
    C.mk_eq_of_notMem_level C.injOn_inclM_minus C.injOn_inclT_minus C.meet_minus ha hb h
  have htop : C.top = Quot.mk _ '' A := by
    simp only [top, A, level, image_union, image_image]
    rfl
  have hbottom : C.bottom = Quot.mk _ '' B := by
    simp only [bottom, B, level, image_union, image_image]
    rfl
  have hA : InjOn f C.top := by
    rw [htop]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    exact hplus (disjoint_left.1 hAB ha) (disjoint_left.1 hAB hb) h
  have hB : InjOn f C.bottom := by
    rw [hbottom]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    exact hminus (disjoint_right.1 hAB ha) (disjoint_right.1 hAB hb) h
  have himage : f '' C.top = f '' C.bottom := by
    simp only [top, bottom, image_union, image_image]
    exact C.top_eq_bottom
  have hcl (s : ℝ) : IsClosed {p : Icc (-1 : ℝ) 1 × C.T | (p.1 : ℝ) = s} :=
    isClosed_eq (continuous_subtype_val.comp continuous_fst) continuous_const
  have hcompact {D : Set M} (hD : IsClosed D) (s : ℝ) :
      IsCompact (C.ofM '' D ∪ C.ofT '' {p | (p.1 : ℝ) = s}) :=
    (hD.isCompact.image (continuous_quot_mk.comp continuous_inl)).union
      ((hcl s).isCompact.image (continuous_quot_mk.comp continuous_inr))
  let e {S : Set C.Preclosure} (hS : IsCompact S) (hi : InjOn f S) : S ≃ₜ f '' S :=
    have := isCompact_iff_compactSpace.1 hS
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn f S hi)
      ((f.continuous.comp continuous_subtype_val).subtype_mk _)
  let h : C.top ≃ₜ C.bottom := (e (hcompact γ.isClosed_rPlus 1) hA).trans
    ((Homeomorph.setCongr himage).trans (e (hcompact γ.isClosed_rMinus (-1)) hB).symm)
  have hf (x : C.top) : f (h x) = f x :=
    congrArg Subtype.val ((e (hcompact γ.isClosed_rMinus (-1)) hB).apply_symm_apply _)
  let F : Quot (fun p q : C.Preclosure => ∃ x : C.top, x = p ∧ h x = q) → Y :=
    Quot.lift f (by rintro _ _ ⟨x, rfl, rfl⟩; exact (hf x).symm)
  have hglue {a b} (ha : a ∈ A) (hb : b ∈ B) (hab : f (Quot.mk _ a) = f (Quot.mk _ b)) :
      (Quot.mk _ (Quot.mk _ a) : Quot fun p q : C.Preclosure => ∃ x : C.top, x = p ∧ h x = q) =
        Quot.mk _ (Quot.mk _ b) :=
    let x : C.top := ⟨Quot.mk _ a, htop ▸ mem_image_of_mem _ ha⟩
    Quot.sound ⟨x, rfl, hB (h x).2 (hbottom ▸ mem_image_of_mem _ hb) ((hf x).trans hab)⟩
  have hF : Function.Bijective F := by
    refine ⟨?_, fun y => ?_⟩
    · rintro ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ hab
      by_cases ha : a ∈ B <;> by_cases hb : b ∈ B
      · exact congrArg _ (hminus (disjoint_right.1 hAB ha) (disjoint_right.1 hAB hb) hab)
      · by_cases hb' : b ∈ A
        · exact (hglue hb' ha hab.symm).symm
        · exact congrArg _ (hminus (disjoint_right.1 hAB ha) hb' hab)
      · by_cases ha' : a ∈ A
        · exact hglue ha' hb hab
        · exact congrArg _ (hminus ha' (disjoint_right.1 hAB hb) hab)
      · exact congrArg _ (hplus ha hb hab)
    · rcases C.cover.ge (mem_univ y) with ⟨x, rfl⟩ | ⟨p, rfl⟩
      exacts [⟨Quot.mk _ (C.ofM x), rfl⟩, ⟨Quot.mk _ (C.ofT p), rfl⟩]
  refine ⟨h, ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hF)
    (continuous_quot_lift _ f.continuous), fun _ => rfl, fun _ => rfl⟩, fun h' ⟨Φ, hM, hT⟩ => ?_⟩
  have hΦ (p : C.Preclosure) : Φ (Quot.mk _ p) = f p := by
    obtain ⟨x | q⟩ := p
    exacts [hM x, hT q]
  refine Homeomorph.ext fun x => Subtype.ext (hB (h' x).2 (h x).2 ?_)
  rw [hf, ← hΦ, ← hΦ]
  exact congrArg Φ (Quot.sound ⟨x, rfl, rfl⟩).symm

end Sutured.SuturedManifold.Closure

end
