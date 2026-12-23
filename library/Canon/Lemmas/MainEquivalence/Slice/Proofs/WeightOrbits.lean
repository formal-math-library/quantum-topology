import Canon.Lemmas.MainEquivalence.Covectors.Proofs.FactorDirection

/-!
# Modules that are finite over a graded algebra

Let a torus act on a module and on an algebra that acts on it.  If the module is finite over the
algebra in a direction, and the weight spaces of the algebra are finite over a subalgebra of
invariants, then the module is finite over the invariants in this direction.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.IsFiniteInDirection.of_weights`: for modules over the operators.
* `SatakeTheory.CoarseFunctor.Joint.IsFiniteAlong.of_weights`: for crystals on products.
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace SatakeTheory.CoarseFunctor.Joint

/-- The elements of a coproduct of copies of a module have finitely many components. -/
theorem exists_components {R : Type*} [Ring R] {N N' : ModuleCat.{u} R} {Λ : Type u}
    {ι : Λ → (N ⟶ N')} (hι : IsColimit (Cofan.mk N' ι)) :
    ∃ q : Λ → (N' ⟶ N), (∀ v x, q v (ι v x) = x) ∧ (∀ v w x, v ≠ w → q w (ι v x) = 0) ∧
      ∀ x, ∃ s : Finset Λ, (∀ v ∉ s, q v x = 0) ∧ ∑ v ∈ s, ι v (q v x) = x := by
  classical
  let φ := hι.coconePointUniqueUpToIso (ModuleCat.coproductCoconeIsColimit fun _ : Λ => N)
  have hφ (v : Λ) (x : N) : φ.hom (ι v x) = DirectSum.lof R Λ (fun _ => N) v x :=
    ConcreteCategory.congr_hom (hι.comp_coconePointUniqueUpToIso_hom
      (ModuleCat.coproductCoconeIsColimit fun _ : Λ => N) ⟨v⟩) x
  have hc (v : Λ) (x : N') : (φ.hom ≫ ModuleCat.ofHom (DirectSum.component R Λ (fun _ => N) v)) x =
      DirectSum.component R Λ (fun _ => N) v (φ.hom x) := rfl
  refine ⟨fun v => φ.hom ≫ ModuleCat.ofHom (DirectSum.component R Λ (fun _ => N) v),
    fun v x => ?_, fun v w x h => ?_, fun x => ⟨DFinsupp.support (φ.hom x), fun v hv => ?_, ?_⟩⟩
  · rw [hc, hφ, DirectSum.component.lof_self]
  · rw [hc, hφ, DirectSum.component.of, dif_neg h]
  · exact DFinsupp.notMem_support_iff.1 hv
  · apply (ConcreteCategory.bijective_of_isIso φ.hom).1
    simp only [map_sum, hφ, hc]
    exact DirectSum.sum_support_of (φ.hom x)

variable {k : Type u} [Field k] {A A₀ : Type u} [CommRing A] [Algebra k A]
  [CommRing A₀] [Algebra k A₀] [Algebra A₀ A] [IsScalarTower k A₀ A] {Λ : Type u} [AddCommGroup Λ]
  {𝒜 : Λ → Submodule A₀ A}

/-- **Modules that are finite over a graded algebra.** Let a torus with characters `Λ` act on a
module and on an algebra that acts, and let the weight spaces of the algebra be finite over `A₀`.
If the module is finite in a direction over the algebra, then it is finite over `A₀`. -/
theorem IsFiniteInDirection.of_weights {R S : Type u} [CommRing R] [Algebra k R] [CommRing S]
    [Algebra k S] {N N' : ModuleCat.{u} (differentialOperators k R)} {β : A →ₐ[k] End N}
    {f : S →ₐ[k] R} {n : ℕ} {c : CoordinateSystem k R (Fin n)} {l : Fin n}
    (h : IsFiniteInDirection β f c l) (h𝒜 : ⨆ w, 𝒜 w = ⊤) (h𝒜' : ∀ w, (𝒜 w).FG)
    {ι : Λ → (N ⟶ N')} (hι : Nonempty (IsColimit (Cofan.mk N' ι))) {g : N ⟶ N'} {e : N' ⟶ N}
    (he : ∀ w, ι w ≫ e = 𝟙 N) (hg : g ≫ e = 𝟙 N)
    (hβ : ∀ w, ∀ a ∈ 𝒜 w, ∃ f' : N' ⟶ N', β a ≫ g = g ≫ f' ∧ ∀ v, ι v ≫ f' = β a ≫ ι (v + w)) :
    IsFiniteInDirection (β.comp (IsScalarTower.toAlgHom k A₀ A)) f c l := by
  obtain ⟨q, hq, hq', hs⟩ := exists_components hι.some
  let p (v : Λ) : N ⟶ N := g ≫ q v
  -- an element is the sum of its weight parts
  have hp (x : N) : ∃ s : Finset Λ, (∀ v ∉ s, p v x = 0) ∧ ∑ v ∈ s, p v x = x := by
    obtain ⟨s, h₀, h₁⟩ := hs (g x)
    refine ⟨s, h₀, ?_⟩
    have h₂ := congrArg e h₁
    rw [map_sum, show e (g x) = x from ConcreteCategory.congr_hom hg x] at h₂
    exact (Finset.sum_congr rfl fun v _ => (ConcreteCategory.congr_hom (he v) _).symm).trans h₂
  -- elements of one weight shift weight parts
  have hw {w : Λ} {a : A} (ha : a ∈ 𝒜 w) (v : Λ) (x : N) :
      p (v + w) ((β a).hom x) = (β a).hom (p v x) := by
    obtain ⟨f', h₁, h₂⟩ := hβ w a ha
    obtain ⟨s, h₀, h₃⟩ := hs (g x)
    have h₄ : g ((β a).hom x) = f' (g x) := ConcreteCategory.congr_hom h₁ x
    have h₅ (u : Λ) : f' (ι u (q u (g x))) = ι (u + w) ((β a).hom (p u x)) :=
      ConcreteCategory.congr_hom (h₂ u) (q u (g x))
    change q (v + w) (g ((β a).hom x)) = _
    rw [h₄, ← h₃, map_sum, map_sum, Finset.sum_congr rfl fun u _ => congrArg _ (h₅ u),
      Finset.sum_eq_single v (fun u _ hu => hq' _ _ _ fun h => hu (add_right_cancel h))
        fun hv => ?_, hq]
    rw [hq, show p v x = 0 from h₀ v hv, map_zero]
  choose s hs hs' using hp
  choose C hC using h𝒜'
  classical
  intro x
  obtain ⟨t, ht⟩ := h x
  let t' : Finset N := (s x).biUnion fun v => t.biUnion fun y => (s y).biUnion fun u =>
    (C (v - u)).image fun a => (β a).hom (p u y)
  refine ⟨t', fun i => ?_⟩
  let Z := AddSubgroup.closure {z | ∃ (a : A₀) (b : S), ∃ y ∈ t',
    z = (β.comp (IsScalarTower.toAlgHom k A₀ A) a).hom (mulOperator (k := k) (f b) • y)}
  change _ ∈ Z
  -- `Z` is stable under the invariants
  have hZ (a : A₀) {z : N} (hz : z ∈ Z) : (β (algebraMap A₀ A a)).hom z ∈ Z := by
    induction hz using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨a', b, y, hy, rfl⟩ := hz
      refine AddSubgroup.subset_closure ⟨a * a', b, y, hy, ?_⟩
      rw [map_mul]
      rfl
    | zero => simp
    | add z z' _ _ h h' => simpa using add_mem h h'
    | neg z _ h => simpa using h
  have hv {v w : Λ} (hv : v ∈ s x) {a : A} (ha : a ∈ 𝒜 w) {y : N} (hy : y ∈ t) (b : S) :
      p v ((β a).hom (mulOperator (k := k) (f b) • y)) ∈ Z := by
    rw [← sub_add_cancel v w, hw ha, map_smul]
    by_cases hu : v - w ∈ s y
    · rw [← hC w] at ha
      induction ha using Submodule.span_induction with
      | mem a ha =>
        refine AddSubgroup.subset_closure ⟨1, b, (β a).hom (p (v - w) y), ?_, by simp⟩
        refine Finset.mem_biUnion.2 ⟨v, hv, Finset.mem_biUnion.2 ⟨y, hy, Finset.mem_biUnion.2
          ⟨v - w, hu, Finset.mem_image_of_mem _ ?_⟩⟩⟩
        rwa [sub_sub_cancel]
      | zero => simp
      | add a a' _ _ h h' =>
        rw [map_add]
        exact add_mem h h'
      | smul a a' _ h =>
        rw [Algebra.smul_def, map_mul]
        exact hZ a h
    · rw [hs y _ hu]
      simp
  rw [← hs' x, Finset.smul_sum]
  refine sum_mem fun v hx => ?_
  rw [← map_smul]
  have hi := ht i
  generalize c.derivOperator l ^ i • x = z at hi ⊢
  induction hi using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨a, b, y, hy, rfl⟩ := hz
    induction (h𝒜 ▸ Submodule.mem_top : a ∈ ⨆ w, 𝒜 w) using Submodule.iSup_induction' with
    | mem w a ha => exact hv hx ha hy b
    | zero => simp
    | add a a' _ _ h h' =>
      rw [map_add]
      exact (map_add (p v).hom _ _).symm ▸ add_mem h h'
  | zero => simp
  | add z z' _ _ h h' => simpa using add_mem h h'
  | neg z _ h => simpa using h

variable [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {W T : ClassicalPrestack k} {F F' : StableHomotopy (isStableCategory_qcoh (W.prod T).deRham)}
  {β : A →ₐ[k] End F}

/-- **Crystals that are finite over a graded algebra.** Let a torus act on a crystal and on an
algebra that acts, and let the weight spaces of the algebra be finite over `A₀`.  If the crystal is
finite along a factor over the algebra, then it is finite over `A₀`. -/
theorem IsFiniteAlong.of_weights {C : ObjectProperty T.obj} (h : IsFiniteAlong β C)
    (h𝒜 : ⨆ w, 𝒜 w = ⊤) (h𝒜' : ∀ w, (𝒜 w).FG)
    {ι : Λ → (F ⟶ F')} (hι : Nonempty (IsColimit (Cofan.mk F' ι))) {g : F ⟶ F'} {e : F' ⟶ F}
    (he : ∀ w, ι w ≫ e = 𝟙 F) (hg : g ≫ e = 𝟙 F)
    (hβ : ∀ w, ∀ a ∈ 𝒜 w, ∃ f' : F' ⟶ F', β a ≫ g = g ≫ f' ∧ ∀ v, ι v ≫ f' = β a ≫ ι (v + w)) :
    IsFiniteAlong (β.comp (IsScalarTower.toAlgHom k A₀ A)) C := by
  intro w u hu P m n _ _ _ hP i j c d l q
  let Φ : _ ⥤ ModuleCat (differentialOperators k ((W.prod T).p.obj P)) :=
    shiftFunctor _ q ⋙ chartModule P
  have h₁ : Nonempty (IsColimit (Cofan.mk (Φ.obj F') fun v => Φ.map (ι v))) :=
    ⟨isColimitCofanMkObjOfIsColimit Φ _ _ hι.some⟩
  refine (h hu m n hP c d l q).of_weights h𝒜 h𝒜' h₁ (g := Φ.map g) (e := Φ.map e)
    (fun v => (Φ.map_comp _ _).symm.trans ((congrArg Φ.map (he v)).trans (Φ.map_id F)))
    ((Φ.map_comp _ _).symm.trans ((congrArg Φ.map hg).trans (Φ.map_id F))) fun v a ha => ?_
  obtain ⟨f', h₂, h₃⟩ := hβ v a ha
  exact ⟨Φ.map f', (Φ.map_comp _ _).symm.trans ((congrArg Φ.map h₂).trans (Φ.map_comp _ _)),
    fun v' => (Φ.map_comp _ _).symm.trans ((congrArg Φ.map (h₃ v')).trans (Φ.map_comp _ _))⟩

end SatakeTheory.CoarseFunctor.Joint

end
