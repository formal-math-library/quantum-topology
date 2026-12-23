import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.RelativeAdjoint.AdjunctionExtension
import Canon.Lemmas.SatakeTheory.Unique.Cobar.Proofs.DiscreteMapsExtending
import Canon.Lemmas.SatakeTheory.Unique.Cobar.Squares

/-!
# Values of maps that are given on a part

The maps `T ⟶ A` over `N` that are given on a part of `T` can be evaluated at the points of `T` and
composed with maps of `A` over `N`.  Composition with a trivial fibration is a trivial fibration.
If `A` is the nerve of a category, transformations are known from their values at points, and so is
whether a square of them commutes.

## Main definitions and results

* `SatakeTheory.MapsExtending.postcomp`, `SatakeTheory.MapsExtending.valueAt`: composition and values.
* `SatakeTheory.MapsExtending.rlp_postcomp`: composition with trivial fibrations.
* `SatakeTheory.MapsExtending.isSquare_of_valueAt_of_isStrictSegal`: squares.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  MorphismProperty InfinityCat

noncomputable section

namespace SatakeTheory.MapsExtending

variable {B T A A' N : SSet.{u}} {t : B ⟶ T} {p : T ⟶ N} {q : A ⟶ N} {q' : A' ⟶ N} {j : B ⟶ A}

variable (t p j) in
/-- Composition of maps with a map of families. -/
def postcomp (g : A ⟶ A') (hg : g ≫ q' = q) :
    MapsExtending t p q j ⟶ MapsExtending t p q' (j ≫ g) :=
  lift (family t p q j ≫ g) (by rw [Category.assoc, hg, family_comp])
    (by rw [reassoc_of% family_base])

/-- The family of composites. -/
theorem whiskerLeft_postcomp (g : A ⟶ A') (hg : g ≫ q' = q) :
    T ◁ postcomp t p j g hg ≫ family t p q' (j ≫ g) = family t p q j ≫ g :=
  whiskerLeft_lift _ _ _

/-- **Composition with a trivial fibration is a trivial fibration.** -/
theorem rlp_postcomp [Mono t] {g : A ⟶ A'} (hg : g ≫ q' = q)
    (h : (monomorphisms SSet.{u}).rlp g) : (monomorphisms SSet.{u}).rlp (postcomp t p j g hg) := by
  intro K L i hi
  have : Mono i := hi
  refine ⟨fun {a b} sq => ?_⟩
  obtain ⟨l, hl, hlB, hlK⟩ := exists_lift_pushoutProduct_of_rlp h t i
    (T ◁ b ≫ family t p q' (j ≫ g)) (fst B L ≫ j) (T ◁ a ≫ family t p q j)
    (by rw [← whisker_exchange_assoc, family_base, whiskerLeft_fst_assoc, Category.assoc])
    (by rw [Category.assoc, ← whiskerLeft_postcomp g hg, ← MonoidalCategory.whiskerLeft_comp_assoc,
      sq.w, MonoidalCategory.whiskerLeft_comp_assoc])
    (by rw [← whisker_exchange_assoc, family_base, whiskerLeft_fst_assoc, whiskerLeft_fst_assoc])
  have hlq : l ≫ q = fst _ _ ≫ p := by
    rw [← hg, reassoc_of% hl, family_comp, whiskerLeft_fst_assoc]
  exact ⟨⟨lift l hlq hlB, hom_ext (by
    rw [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_lift, hlK]), hom_ext (by
    rw [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_postcomp, ← Category.assoc,
      whiskerLeft_lift, hl])⟩⟩

variable (t p q j) in
/-- The value at a point. -/
def valueAt (v : T _⦋0⦌) : MapsExtending t p q j ⟶ A :=
  CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) ≫ family t p q j

/-- The values of a family of maps at a point. -/
theorem comp_valueAt {Q : SSet.{u}} (g : Q ⟶ MapsExtending t p q j) (v : T _⦋0⦌) :
    g ≫ valueAt t p q j v =
      CartesianMonoidalCategory.lift (SSet.const v) (𝟙 Q) ≫ T ◁ g ≫ family t p q j := by
  rw [valueAt, comp_lift_assoc, comp_const, Category.comp_id, lift_whiskerLeft_assoc,
    Category.id_comp]

/-- The value of a map at a point. -/
theorem valueAt_vertex {Φ : T ⟶ A} (hΦ : Φ ≫ q = p) (hΦj : t ≫ Φ = j) (v : T _⦋0⦌) :
    (valueAt t p q j v).app _ (vertex Φ hΦ hΦj) = Φ.app _ v := by
  have h := comp_valueAt (SSet.const (vertex Φ hΦ hΦj) : T ⟶ _) v
  rw [whiskerLeft_const, lift_fst_assoc, const_comp, const_comp] at h
  simpa only [SSet.const_app_vertex] using congrArg (fun f : T ⟶ A => f.app _ v) h

/-- The value of a transformation at a point. -/
theorem valueAt_app_one (v : T _⦋0⦌) (e : MapsExtending t p q j _⦋1⦌) :
    (valueAt t p q j v).app _ e = (family t p q j).app _ (T.σ 0 v, e) :=
  congrArg (fun x => (family t p q j).app _ (x, e)) (InfinityCat.const_app_one v e)

/-- The value of a homotopy at a point. -/
theorem valueAt_edge {h : T ⊗ Δ[1] ⟶ A} {hq : h ≫ q = fst T Δ[1] ≫ p}
    {hj : t ▷ Δ[1] ≫ h = fst B Δ[1] ≫ j} (v : T _⦋0⦌) :
    (valueAt t p q j v).app _ (edge h hq hj) = SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (SSet.const v) (𝟙 Δ[1]) ≫ h) := by
  rw [edge, ← SSet.yonedaEquiv_comp, comp_valueAt, whiskerLeft_lift]

/-- The value of a composite at a point. -/
theorem postcomp_comp_valueAt (g : A ⟶ A') (hg : g ≫ q' = q) (v : T _⦋0⦌) :
    postcomp t p j g hg ≫ valueAt t p q' (j ≫ g) v = valueAt t p q j v ≫ g := by
  rw [comp_valueAt, whiskerLeft_postcomp, valueAt, Category.assoc]

/-- The value of a restricted map. -/
theorem precompMap_comp_valueAt {T' : SSet.{u}} {t' : B ⟶ T'} {p' : T' ⟶ N} (s : T' ⟶ T)
    (hp : s ≫ p = p') (hB : t' ≫ s = t) (v : T' _⦋0⦌) :
    precompMap q j s hp hB ≫ valueAt t' p' q j v = valueAt t p q j (s.app _ v) := by
  rw [comp_valueAt, whiskerLeft_precompMap, lift_whiskerRight_assoc, const_comp, valueAt]

/-- Transformations are homotopies over the base. -/
theorem exists_eq_edge {Φ Ψ : T ⟶ A} {hΦ : Φ ≫ q = p} {hΦj : t ≫ Φ = j} {hΨ : Ψ ≫ q = p}
    {hΨj : t ≫ Ψ = j} (e : Edge (vertex Φ hΦ hΦj) (vertex Ψ hΨ hΨj)) :
    ∃ (h : T ⊗ Δ[1] ⟶ A) (hq : h ≫ q = fst T Δ[1] ≫ p) (hj : t ▷ Δ[1] ≫ h = fst B Δ[1] ≫ j),
      ι₀ ≫ h = Φ ∧ ι₁ ≫ h = Ψ ∧ e.edge = edge h hq hj := by
  have : Epi (fst T Δ[0]) := epi_of_epi_fac (h := 𝟙 T) (lift_fst (𝟙 T)
    (stdSimplex.isTerminalObj₀.from T))
  have key : ∀ i : Fin 2, T ◁ stdSimplex.δ i ≫ T ◁ SSet.yonedaEquiv.symm e.edge ≫ family t p q j =
      T ◁ SSet.yonedaEquiv.symm ((MapsExtending t p q j).δ i e.edge) ≫ family t p q j := fun i => by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
  refine ⟨T ◁ SSet.yonedaEquiv.symm e.edge ≫ family t p q j, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, family_comp, whiskerLeft_fst_assoc]
  · rw [← whisker_exchange_assoc, family_base, whiskerLeft_fst_assoc]
  · have h := key 1
    rwa [whiskerLeft_δ_one_eq, Category.assoc, e.src_eq, SSet.yonedaEquiv_symm_zero,
      whiskerLeft_const, cancel_epi] at h
  · have h := key 0
    rwa [whiskerLeft_δ_zero_eq, Category.assoc, e.tgt_eq, SSet.yonedaEquiv_symm_zero,
      whiskerLeft_const, cancel_epi] at h
  · refine SSet.yonedaEquiv.symm.injective (hom_ext ?_)
    rw [edge, Equiv.symm_apply_apply, whiskerLeft_lift]

section Segal

variable [A.IsStrictSegal]

/-- Transformations of maps into a strict Segal space with the same values are equal. -/
theorem edge_ext {e e' : MapsExtending t p q j _⦋1⦌}
    (h : ∀ i, (MapsExtending t p q j).δ i e = (MapsExtending t p q j).δ i e')
    (hv : ∀ v, (valueAt t p q j v).app _ e = (valueAt t p q j v).app _ e') : e = e' := by
  have key : ∀ i : Fin 2, T ◁ stdSimplex.δ i ≫ T ◁ SSet.yonedaEquiv.symm e ≫ family t p q j =
      T ◁ stdSimplex.δ i ≫ T ◁ SSet.yonedaEquiv.symm e' ≫ family t p q j := fun i => by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, h]
  have : Epi (fst T Δ[0]) := epi_of_epi_fac (h := 𝟙 T) (lift_fst (𝟙 T)
    (stdSimplex.isTerminalObj₀.from T))
  refine SSet.yonedaEquiv.symm.injective (hom_ext (cylinder_hom_ext ?_ ?_ fun v => ?_))
  · have h₁ := key 1
    rwa [whiskerLeft_δ_one_eq, Category.assoc, Category.assoc, cancel_epi] at h₁
  · have h₀ := key 0
    rwa [whiskerLeft_δ_zero_eq, Category.assoc, Category.assoc, cancel_epi] at h₀
  · have h := hv v
    rw [valueAt_app_one, valueAt_app_one] at h
    have he : ∀ e : MapsExtending t p q j _⦋1⦌,
        (SSet.yonedaEquiv.symm e).app _ (SSet.yonedaEquiv (𝟙 Δ[1])) = e := fun e =>
      (SSet.yonedaEquiv_comp (𝟙 _) _).symm.trans (by
        rw [Category.id_comp, Equiv.apply_symm_apply])
    refine Eq.trans ?_ (h.trans ?_)
    · exact congrArg (fun y => (family t p q j).app _ (T.σ 0 v, y)) (he e)
    · exact congrArg (fun y => (family t p q j).app _ (T.σ 0 v, y)) (he e').symm

/-- Squares of transformations of maps into a strict Segal space commute if they do at points. -/
theorem isSquare_of_valueAt_of_isStrictSegal [InnerFibration q]
    {x y z w : MapsExtending t p q j _⦋0⦌}
    (a : Edge x y) (b : Edge y w) (c : Edge x z) (d : Edge z w)
    (h : ∀ v, IsSquare ((valueAt t p q j v).app _ a.edge) ((valueAt t p q j v).app _ b.edge)
      ((valueAt t p q j v).app _ c.edge) ((valueAt t p q j v).app _ d.edge)) :
    IsSquare a.edge b.edge c.edge d.edge := by
  obtain ⟨l, ⟨S⟩⟩ := exists_compStruct a b
  obtain ⟨l', ⟨S'⟩⟩ := exists_compStruct c d
  refine ⟨S.simplex, S'.simplex, S.d₂, S.d₀, S'.d₂, S'.d₀, edge_ext (fun i => ?_) fun v => ?_⟩
  · rw [S.d₁, S'.d₁]
    fin_cases i
    · exact l.tgt_eq.trans l'.tgt_eq.symm
    · exact l.src_eq.trans l'.src_eq.symm
  · obtain ⟨σ, τ, h₁, h₂, h₃, h₄, h₅⟩ := h v
    have hσ : (valueAt t p q j v).app _ S.simplex = σ := eq_of_δ_two_of_δ_zero
      (by rw [← SSet.δ_naturality_apply, S.d₂, h₁]) (by rw [← SSet.δ_naturality_apply, S.d₀, h₂])
    have hτ : (valueAt t p q j v).app _ S'.simplex = τ := eq_of_δ_two_of_δ_zero
      (by rw [← SSet.δ_naturality_apply, S'.d₂, h₃]) (by rw [← SSet.δ_naturality_apply, S'.d₀, h₄])
    rw [SSet.δ_naturality_apply, SSet.δ_naturality_apply, hσ, hτ, h₅]

end Segal

end SatakeTheory.MapsExtending

end
