import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations
import Canon.Lemmas.InfinityCat.SliceLifting
import Canon.Lemmas.SSet.CoconeSpaceAltSlice
import Canon.Lemmas.SSet.CommaNerve
import Canon.Lemmas.SSet.HomSpaceNerveCat

/-!
# Colimits and compact objects in a contractible simplicial set

Let `C` be a simplicial set whose map to the point is a trivial fibration, a contractible Kan
complex.  A map on `A ⊗ Δ[1]` and two maps on `B` that agree with its ends extend to `B ⊗ Δ[1]`,
for every simplicial subset `A` of `B`.  So the mapping spaces, the cocone spaces and the comma
objects over `C` are trivial: every cocone is a colimit cocone, every diagram has a cocone at
every vertex, and every vertex is `κ`-compact for every `κ`.

## Main results

* `SSet.isWeakEquivalence_of_trivialFibrations`: trivial fibrations are weak equivalences.
* `SSet.exists_extension_ends_of_contractible`: the extension property.
* `SSet.isColimitCocone_of_contractible`, `SSet.exists_coconeApex_eq_of_contractible`.
* `SSet.trivialFibrations_comma_toProd_of_contractible`.
-/

universe w u

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Simplicial Opposite InfinityCat

namespace SSet

section TrivialFibration

variable {X Y Z : SSet.{u}}

/-- A trivial fibration is a weak equivalence: it has a section, and the composite with the
section is homotopic to the identity over the target. -/
theorem isWeakEquivalence_of_trivialFibrations {f : X ⟶ Y} (hf : trivialFibrations f) :
    IsWeakEquivalence f := by
  have := hf (⊥ : Y.Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
  have sqs : CommSq (Subcomplex.isInitialBot.to X) (⊥ : Y.Subcomplex).ι f (𝟙 Y) :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  obtain ⟨g, hg₀, hg₁, -⟩ := exists_glueEnds (⊥ : X.Subcomplex)
    (fst _ _ ≫ (⊥ : X.Subcomplex).ι) (f ≫ sqs.lift) (𝟙 X)
    (Subcomplex.isInitialBot.hom_ext _ _) (Subcomplex.isInitialBot.hom_ext _ _)
  have := hf ((⊥ : X.Subcomplex).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).ι
    (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq g ((⊥ : X.Subcomplex).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).ι f
      (fst X Δ[1] ≫ f) := ⟨by
    ext d y
    change f.app d (g.app d y) = f.app d y.1.1
    rcases (Subcomplex.mem_unionProd_iff _ _ y.1).1 y.2 with h | h
    · obtain ⟨j, hj⟩ := exists_eq_endSimplex_of_mem_boundary h
      fin_cases j
      · rw [hg₀ d y hj]
        exact congrArg (fun φ : Y ⟶ Y => φ.app d (f.app d y.1.1)) sqs.fac_right
      · rw [hg₁ d y hj]
        rfl
    · exact absurd h (by simp)⟩
  have hends : ∀ (d : SimplexCategoryᵒᵖ) (x : X.obj d) (j : Fin 2),
      (x, endSimplex d j) ∈
        ((⊥ : X.Subcomplex).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj d := fun d x j =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  let H : Homotopy (f ≫ sqs.lift) (𝟙 X) := RelativeMorphism.Homotopy.mk sq.lift
    (by
      ext d x
      exact (congrArg (fun φ => φ.app d ⟨(x, endSimplex d 0), hends d x 0⟩) sq.fac_left).trans
        (hg₀ d _ rfl))
    (by
      ext d x
      exact (congrArg (fun φ => φ.app d ⟨(x, endSimplex d 1), hends d x 1⟩) sq.fac_left).trans
        (hg₁ d _ rfl))
    (by
      ext k ⟨⟨x, hx⟩, _⟩
      exact False.elim hx)
  intro K _
  refine ⟨fun k => ⟨sqs.lift ≫ k, ?_⟩, fun h h' hh => ?_⟩
  · refine .rel _ _ ⟨?_⟩
    have H' : Homotopy ((f ≫ sqs.lift) ≫ k) (𝟙 X ≫ k) :=
      RelativeMorphism.Homotopy.postcomp H (RelativeMorphism.botEquiv.symm k)
        (Subcomplex.isInitialBot.hom_ext _ _)
    simpa using H'
  · have e := eqvGen_homotopy_precomp sqs.lift hh
    rwa [reassoc_of% sqs.fac_right, reassoc_of% sqs.fac_right] at e

end TrivialFibration

section Contractible

variable {C K B : SSet.{u}}

/-- In a contractible simplicial set a map on `A ⊗ Δ[1]` and two maps on `B` that agree with its
ends extend to one map on `B ⊗ Δ[1]`. -/
theorem exists_extension_ends_of_contractible (hC : trivialFibrations (toUnit C))
    (A : B.Subcomplex) (G : (A : SSet.{u}) ⊗ Δ[1] ⟶ C) (g₀ g₁ : B ⟶ C)
    (h₀ : ι₀ ≫ G = A.ι ≫ g₀) (h₁ : ι₁ ≫ G = A.ι ≫ g₁) :
    ∃ H : B ⊗ Δ[1] ⟶ C, A.ι ▷ Δ[1] ≫ H = G ∧ ι₀ ≫ H = g₀ ∧ ι₁ ≫ H = g₁ := by
  obtain ⟨f, hf₀, hf₁, hfG⟩ := exists_glueEnds A G g₀ g₁ h₀ h₁
  have := hC (A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).ι
    (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq f (A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).ι (toUnit C)
      (toUnit _) := ⟨toUnit_unique _ _⟩
  have hends : ∀ (d : SimplexCategoryᵒᵖ) (x : B.obj d) (j : Fin 2),
      (x, endSimplex d j) ∈ (A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj d :=
    fun d x j => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  refine ⟨sq.lift, ?_, ?_, ?_⟩
  · ext d ⟨a, t⟩
    exact (congrArg (fun φ => φ.app d ⟨(a.1, t),
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr a.2)⟩) sq.fac_left).trans (hfG d _ a.2)
  · ext d x
    exact (congrArg (fun φ => φ.app d ⟨(x, endSimplex d 0), hends d x 0⟩) sq.fac_left).trans
      (hf₀ d _ rfl)
  · ext d x
    exact (congrArg (fun φ => φ.app d ⟨(x, endSimplex d 1), hends d x 1⟩) sq.fac_left).trans
      (hf₁ d _ rfl)

/-- Exchanging the two factors turns an end of `B ⊗ Δ[1]` into the same end of `Δ[1] ⊗ B`. -/
theorem lift_const_comp_lift_snd_fst (B : SSet.{u}) :
    lift (const (stdSimplex.obj₀Equiv.symm 0) : B ⟶ Δ[1]) (𝟙 B) ≫ lift (snd Δ[1] B) (fst Δ[1] B) =
        ι₀ ∧
      lift (const (stdSimplex.obj₀Equiv.symm 1) : B ⟶ Δ[1]) (𝟙 B) ≫
          lift (snd Δ[1] B) (fst Δ[1] B) = ι₁ := by
  constructor <;> ext n x <;> rfl

/-- The same extension property, with the interval as the left factor. -/
theorem exists_extension_ends_left_of_contractible (hC : trivialFibrations (toUnit C))
    (A : B.Subcomplex) (G : Δ[1] ⊗ (A : SSet.{u}) ⟶ C) (g₀ g₁ : B ⟶ C)
    (h₀ : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ G = A.ι ≫ g₀)
    (h₁ : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ G = A.ι ≫ g₁) :
    ∃ H : Δ[1] ⊗ B ⟶ C, Δ[1] ◁ A.ι ≫ H = G ∧
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 B) ≫ H = g₀ ∧
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 B) ≫ H = g₁ := by
  obtain ⟨H, hG, hH₀, hH₁⟩ := exists_extension_ends_of_contractible hC A
    (lift (snd (A : SSet.{u}) Δ[1]) (fst (A : SSet.{u}) Δ[1]) ≫ G) g₀ g₁
    (by rw [← h₀]; ext n x; rfl) (by rw [← h₁]; ext n x; rfl)
  refine ⟨lift (snd Δ[1] B) (fst Δ[1] B) ≫ H, ?_, ?_, ?_⟩
  · ext n ⟨t, a⟩
    exact congrArg (fun φ : (A : SSet.{u}) ⊗ Δ[1] ⟶ C => φ.app n (a, t)) hG
  · rw [← Category.assoc, (lift_const_comp_lift_snd_fst B).1, hH₀]
  · rw [← Category.assoc, (lift_const_comp_lift_snd_fst B).2, hH₁]

/-- The mapping spaces of a contractible simplicial set are contractible. -/
theorem trivialFibrations_toUnit_homSpace_of_contractible (hC : trivialFibrations (toUnit C))
    (x y : C _⦋0⦌) : trivialFibrations (toUnit (homSpace C x y)) := by
  rw [trivialFibrations_toUnit_iff_boundary]
  intro n k
  obtain ⟨H, hH, hH₀, hH₁⟩ := exists_extension_ends_left_of_contractible hC _
    (homSpaceCylinder k) (const x) (const y)
    (by rw [lift_const_zero_homSpaceCylinder, comp_const])
    (by rw [lift_const_one_homSpaceCylinder, comp_const])
  obtain ⟨d, hd⟩ := exists_homSpaceCylinder_eq H hH₀ hH₁
  exact ⟨d, homSpaceCylinder_injective (by rw [homSpaceCylinder_comp, hd, hH])⟩

/-- The cocone spaces over a contractible simplicial set are contractible. -/
theorem trivialFibrations_toUnit_coconeSpace_of_contractible (hC : trivialFibrations (toUnit C))
    (p : K ⟶ C) : trivialFibrations (toUnit (coconeSpace p)) := by
  rw [trivialFibrations_toUnit_iff_boundary]
  intro n k
  obtain ⟨v, hv⟩ := (trivialFibrations_toUnit_iff_boundary C).1 hC n (k ≫ pullback.snd _ _)
  let S : (K ⊗ Δ[n]).Subcomplex := Subcomplex.range (K ◁ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι)
  have hmono : Mono (K ◁ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι) := by
    rw [NatTrans.mono_iff_mono_app]
    intro d
    rw [mono_iff_injective]
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    exact Prod.ext (show a = a' from congrArg Prod.fst h)
      (Subtype.ext (show b.1 = b'.1 from congrArg Prod.snd h))
  let e : K ⊗ ((∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex) : SSet.{u}) ≅ (S : SSet.{u}) :=
    asIso (Subcomplex.toRange _)
  have he : e.hom ≫ S.ι = K ◁ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι :=
    Subcomplex.toRange_ι _
  have hge : e.inv ≫ (K ◁ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι) = S.ι := by
    rw [← he, e.inv_hom_id_assoc]
  obtain ⟨H, hH, hH₀, hH₁⟩ := exists_extension_ends_of_contractible hC S
    ((e.inv ▷ Δ[1]) ≫ coconeSpaceCylinder k) (fst K Δ[n] ≫ p) (snd K Δ[n] ≫ v)
    (by rw [ι₀_comp_assoc, ι₀_coconeSpaceCylinder, ← hge, Category.assoc, whiskerLeft_fst_assoc])
    (by rw [ι₁_comp_assoc, ι₁_coconeSpaceCylinder, ← hge, Category.assoc, whiskerLeft_snd_assoc,
      hv])
  obtain ⟨d, hd, hdv⟩ := exists_coconeSpaceCylinder_eq H v hH₀ hH₁
  refine ⟨d, coconeSpace_hom_ext_cylinder ?_ (by rw [Category.assoc, hdv, hv])⟩
  rw [coconeSpaceCylinder_comp, hd, ← he, comp_whiskerRight, Category.assoc, hH,
    ← comp_whiskerRight_assoc, e.hom_inv_id, MonoidalCategory.id_whiskerRight, Category.id_comp]

/-- In a contractible simplicial set every cocone is a colimit cocone. -/
theorem isColimitCocone_of_contractible (hC : trivialFibrations (toUnit C)) {p : K ⟶ C}
    (c : (coconeSpace p) _⦋0⦌) : IsColimitCocone c := fun d =>
  trivialFibrations_toUnit_homSpace_of_contractible
    (trivialFibrations_toUnit_coconeSpace_of_contractible hC p) c d

/-- In a contractible simplicial set every diagram has a cocone with any given apex. -/
theorem exists_coconeApex_eq_of_contractible (hC : trivialFibrations (toUnit C)) (p : K ⟶ C)
    (x : C _⦋0⦌) : ∃ c : (coconeSpace p) _⦋0⦌, coconeApex c = x := by
  obtain ⟨H, -, hH₀, hH₁⟩ := exists_extension_ends_of_contractible hC (⊥ : K.Subcomplex)
    (fst _ _ ≫ (⊥ : K.Subcomplex).ι ≫ p) p (const x)
    (Subcomplex.isInitialBot.hom_ext _ _) (Subcomplex.isInitialBot.hom_ext _ _)
  obtain ⟨c, -, hc⟩ := exists_coconeCylinder_eq H x hH₀ hH₁
  exact ⟨c, hc⟩

/-- The end of a map `Δ[1] ⊗ W ⟶ C` over a vertex of `Δ[1]`, in its two forms. -/
theorem whiskerRight_const_comp_eq {W : SSet.{u}} (H : Δ[1] ⊗ W ⟶ C) (i : Fin 2) :
    (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ W ≫ H =
      snd Δ[0] W ≫ lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 W) ≫ H := by
  ext n x
  rfl

/-- A map to the comma object `p ↓ q` is the same as a map to the product with a homotopy between
the two composites. -/
theorem exists_commaLift {E F W : SSet.{u}} (p : E ⟶ C) (q : F ⟶ C) (b : W ⟶ E ⊗ F)
    (H : Δ[1] ⊗ W ⟶ C)
    (h₀ : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 W) ≫ H = b ≫ fst E F ≫ p)
    (h₁ : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 W) ≫ H = b ≫ snd E F ≫ q) :
    ∃ l : W ⟶ comma p q, uncurry (l ≫ comma.toArrow p q) = H ∧ l ≫ comma.toProd p q = b := by
  refine ⟨pullback.lift (curry H) b ?_, ?_, pullback.lift_snd _ _ _⟩
  · apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, tensorHom_fst]
      refine (curry_comp_eHomWhiskerRight _ _).trans ?_
      rw [whiskerRight_const_comp_eq, h₀, ← comp_toEHomStdSimplexZero]
      simp only [Category.assoc]
    · simp only [Category.assoc, tensorHom_snd]
      refine (curry_comp_eHomWhiskerRight _ _).trans ?_
      rw [whiskerRight_const_comp_eq, h₁, ← comp_toEHomStdSimplexZero]
      simp only [Category.assoc]
  · exact (congrArg uncurry (pullback.lift_fst _ _ _)).trans (uncurry_curry _)

/-- The homotopy of a map to the comma object joins the two composites of its projection. -/
theorem comma_ends {E F W : SSet.{u}} (p : E ⟶ C) (q : F ⟶ C) (a : W ⟶ comma p q) :
    lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 W) ≫ uncurry (a ≫ comma.toArrow p q) =
        a ≫ comma.toProd p q ≫ fst E F ≫ p ∧
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 W) ≫ uncurry (a ≫ comma.toArrow p q) =
        a ≫ comma.toProd p q ≫ snd E F ≫ q := by
  have h := congrArg (a ≫ ·) (pullback.condition (f := lift (C.evVertex 0) (C.evVertex 1))
    (g := (p ≫ C.toEHomStdSimplexZero) ⊗ₘ (q ≫ C.toEHomStdSimplexZero)))
  have h₀ := congrArg (· ≫ fst _ _) h
  have h₁ := congrArg (· ≫ snd _ _) h
  erw [Category.assoc, Category.assoc, lift_fst, Category.assoc, Category.assoc, tensorHom_fst]
    at h₀
  erw [Category.assoc, Category.assoc, lift_snd, Category.assoc, Category.assoc, tensorHom_snd]
    at h₁
  have key : ∀ (g : W ⟶ (ihom Δ[1]).obj C) (i : Fin 2) (f : W ⟶ C),
      g ≫ C.evVertex i = f ≫ C.toEHomStdSimplexZero →
      lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 W) ≫ uncurry g = f := by
    intro g i f hf
    rw [← curry_uncurry g, comp_toEHomStdSimplexZero] at hf
    have e := curry_injective ((curry_comp_eHomWhiskerRight _ _).symm.trans hf)
    rw [whiskerRight_const_comp_eq] at e
    have e' := congrArg (lift (stdSimplex.isTerminalObj₀.from W) (𝟙 W) ≫ ·) e
    simpa using e'
  exact ⟨key _ 0 _ ((Category.assoc _ _ _).trans (h₀.trans (by simp only [Category.assoc]; rfl))),
    key _ 1 _ ((Category.assoc _ _ _).trans (h₁.trans (by simp only [Category.assoc]; rfl)))⟩

/-- Over a contractible simplicial set a comma object is trivially fibred over the product. -/
theorem trivialFibrations_comma_toProd_of_contractible (hC : trivialFibrations (toUnit C))
    {E F : SSet.{u}} (p : E ⟶ C) (q : F ⟶ C) : trivialFibrations (comma.toProd p q) := by
  rw [trivialFibrations, rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {a b} sq => ?_⟩
  have hends : ∀ {W : SSet.{u}} (a : W ⟶ comma p q),
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 W) ≫ uncurry (a ≫ comma.toArrow p q) =
          a ≫ comma.toProd p q ≫ fst E F ≫ p ∧
        lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 W) ≫ uncurry (a ≫ comma.toArrow p q) =
          a ≫ comma.toProd p q ≫ snd E F ≫ q := fun a => comma_ends p q a
  obtain ⟨H, hH, hH₀, hH₁⟩ := exists_extension_ends_left_of_contractible hC _
    (uncurry (a ≫ comma.toArrow p q)) (b ≫ fst E F ≫ p) (b ≫ snd E F ≫ q)
    (by rw [(hends a).1, ← Category.assoc a, sq.w, Category.assoc])
    (by rw [(hends a).2, ← Category.assoc a, sq.w, Category.assoc])
  obtain ⟨l, hl, hlb⟩ := exists_commaLift p q b H hH₀ hH₁
  exact ⟨⟨⟨l, pullback.hom_ext (uncurry_injective (by
    change uncurry (_ ≫ l ≫ comma.toArrow p q) = uncurry (a ≫ comma.toArrow p q)
    rw [uncurry_natural_left, hl, hH]))
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hlb).trans sq.w.symm)), hlb⟩⟩⟩

end Contractible

end SSet
