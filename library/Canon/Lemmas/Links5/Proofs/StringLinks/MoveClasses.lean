/-
`C_k`-equivalence of classes of string links in vertical position.
-/
import Canon.Bridge.Proofs.Clasper.PureBraid.ModelChange
import Canon.Clasper.StringLinkCkMonoid
import Canon.Lemmas.Clasper.VerticalSurgery
import Canon.Lemmas.Links5.Proofs.StringLinks.SimpleMoves
import Canon.Lemmas.Links5.Proofs.StringLinks.VerticalPosition
import Canon.Other.Proofs.Lemmas.FiniteType.Goussarov.CkMonotone

/-!
# `C_k`-equivalence of classes of string links

The congruence on the monoid of string links in vertical position is `C_k`-equivalence of the
string links themselves, with arbitrary string links in between.

## Main results

* `Links5.isSimpleCMove_of_equivalent`: a simple move carried along an ambient isotopy.
* `Links5.cEquiv_mk_iff`: equivalence of classes is simple `C_k`-equivalence of string links.
* `Links5.cEquiv_mk_iff_isCkEquivalent`: it is made of braids of trees in balls.
* `Links5.cEquiv_le`: the relations get finer as `k` grows.
-/

open Set
open Clasper Clasper.Link StringLinkClass
open scoped Manifold ContDiff

noncomputable section

namespace Links5

section Moves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {a c k : ℕ} {P : Fin a × Bool → M}

/-- A diffeomorphism carries a simple clasper to a simple one. -/
theorem isSimple_mapDiffeomorph {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*}
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    {o' : Manifold.Orientation I' M'} {γ : Set M} {γ' : Set M'} {G : GraphClasper o γ}
    (h : G.IsSimple) (Φ : M ≃ₘ^∞⟮I, I'⟯ M')
    (hor : o.Preserves o' Φ) (hγ : ∀ x, Φ x ∈ γ' ↔ x ∈ γ) :
    (G.mapDiffeomorph Φ hor hγ).IsSimple := fun d => by
  obtain ⟨x, hx⟩ := h d
  refine ⟨Φ x, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨⟨y, hy, rfl⟩, hy'⟩
    exact congrArg Φ (hx.subset ⟨hy, (hγ y).1 hy'⟩)
  · rintro _ rfl
    have hx' := hx.symm.subset rfl
    exact ⟨⟨x, hx'.1, rfl⟩, (hγ x).2 hx'.2⟩

/-- An orientation-preserving diffeomorphism carries links joined by simple moves to such links. -/
theorem simpleCEquivalent_mapDiffeomorph [T2Space M] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M'] [T2Space M']
    {o' : Manifold.Orientation I' M'} {P' : Fin a × Bool → M'} {γ γ' : Link I M P c}
    (h : γ.SimpleCEquivalent o k γ') (Φ : M ≃ₘ^∞⟮I, I'⟯ M') (hP : ∀ e, Φ (P e) = P' e)
    (hor : o.Preserves o' Φ) (hor' : o'.Preserves o Φ.symm) :
    (γ.mapDiffeomorph Φ hP).SimpleCEquivalent o' k (γ'.mapDiffeomorph Φ hP) := by
  induction h with
  | rel γ γ' h =>
    refine .rel _ _ (h.imp ?_ fun h => h.mapDiffeomorph Φ hP)
    rintro ⟨G, γ₁, ht, hst, hs, hk, ⟨f, hf, harc, hcirc⟩, he⟩
    have hγ := γ.apply_mem_carrier_mapDiffeomorph_iff Φ hP
    exact ⟨G.mapDiffeomorph Φ hor hγ, γ₁.mapDiffeomorph Φ hP, ht.mapDiffeomorph Φ hor hγ,
      hst.mapDiffeomorph Φ hor hγ, isSimple_mapDiffeomorph hs Φ hor hγ, hk,
      ⟨_, hf.mapDiffeomorph Φ hor hor' hγ, fun i t => by simp [harc], fun j s => by simp [hcirc]⟩,
      he.mapDiffeomorph Φ hP⟩
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact ih.symm _ _
  | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'

omit [IsManifold I ∞ M] in
/-- A diffeomorphism that carries a link to another, up to the parameters, carries its points. -/
theorem carrier_eq_image {γ δ : Link I M P c} {ψ : M ≃ₘ⟮I, I⟯ M}
    (ha : ∀ i, ∃ φ : Icc (0 : ℝ) 1 ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ Icc (0 : ℝ) 1,
      φ (0 : unitInterval) = (0 : unitInterval) ∧ ∀ t, δ.arc i t = ψ (γ.arc i (φ t)))
    (hc : ∀ j, ∃ φ : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ,
      (∀ s, φ (s + 2 * Real.pi) = φ s + 2 * Real.pi) ∧ ∀ s, δ.toFun j s = ψ (γ.toFun j (φ s))) :
    δ.carrier = ψ '' γ.carrier := by
  ext y
  simp only [mem_carrier, mem_image]
  constructor
  · rintro (⟨i, t, rfl⟩ | ⟨j, s, rfl⟩)
    · obtain ⟨φ, -, hφ⟩ := ha i
      exact ⟨_, .inl ⟨i, φ t, rfl⟩, (hφ t).symm⟩
    · obtain ⟨φ, -, hφ⟩ := hc j
      exact ⟨_, .inr ⟨j, φ s, rfl⟩, (hφ s).symm⟩
  · rintro ⟨x, ⟨i, t, rfl⟩ | ⟨j, s, rfl⟩, rfl⟩
    · obtain ⟨φ, -, hφ⟩ := ha i
      exact .inl ⟨i, φ.symm t, by rw [hφ, φ.apply_symm_apply]⟩
    · obtain ⟨φ, -, hφ⟩ := hc j
      exact .inr ⟨j, φ.symm s, by rw [hφ, φ.apply_symm_apply]⟩

/-- **A simple move can start at any ambient isotopic link.** -/
theorem isSimpleCMove_of_equivalent [FiniteDimensional ℝ E] [T2Space M] {γ γ' δ : Link I M P c}
    (h : γ.IsSimpleCMove o k γ') (he : γ.Equivalent δ) : δ.IsSimpleCMove o k γ' := by
  obtain ⟨T, γ₁, hT, hS, hs, hk, ⟨f, hf, harc, hcirc⟩, h'⟩ := h
  obtain ⟨ψ, hψ, hψ0, hψP, ha, hc⟩ := id he
  have hor := o.preserves_of_diffeomorph_family ψ hψ hψ0 1
  have hor' := hor.diffeomorph_symm
  have hγ : ∀ x, ψ 1 x ∈ δ.carrier ↔ x ∈ γ.carrier := fun x => by
    rw [carrier_eq_image ha hc]
    exact (ψ 1).injective.mem_set_image
  obtain ⟨δ₁, hδ₁, harc', hcirc'⟩ :=
    exists_isSurgery_of_isSurgeryMap (hf.mapDiffeomorph (ψ 1) hor hor' hγ)
  refine ⟨_, δ₁, hT.mapDiffeomorph (ψ 1) hor hγ, hS.mapDiffeomorph (ψ 1) hor hγ,
    isSimple_mapDiffeomorph hs (ψ 1) hor hγ, hk, hδ₁, Equivalent.trans (Equivalent.symm ?_) h'⟩
  refine ⟨ψ, hψ, hψ0, hψP, fun i => ?_, fun j => ?_⟩
  · obtain ⟨φ, h0, hφ⟩ := ha i
    exact ⟨φ, h0, fun t => by simp [harc', hφ, harc]⟩
  · obtain ⟨φ, h0, hφ⟩ := hc j
    exact ⟨φ, h0, fun t => by simp [hcirc', hφ, hcirc]⟩

end Moves

/-- The plane has dimension two. -/
theorem fact_finrank_plane : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] fact_finrank_plane

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {o : Manifold.Orientation I S} {n k l : ℕ} {x : Fin n ↪ I.interior S}

/-- **Equivalence of classes is simple `C_k`-equivalence of string links.** -/
theorem cEquiv_mk_iff {γ γ' : VerticalStringLink I x} : cEquiv o x k (mk γ) (mk γ') ↔
    γ.toStringLink.SimpleCEquivalent (o.prod (.icc 0 1)) k γ'.toStringLink := by
  constructor
  · have key : ∀ a b, Relation.EqvGen (IsSimpleCStep o k) a b → ∀ γ γ' : VerticalStringLink I x,
        mk γ = a → mk γ' = b →
          γ.toStringLink.SimpleCEquivalent (o.prod (.icc 0 1)) k γ'.toStringLink := by
      have hiso : ∀ {γ γ' : VerticalStringLink I x}, mk γ = mk γ' →
          γ.toStringLink.SimpleCEquivalent (o.prod (.icc 0 1)) k γ'.toStringLink := fun h =>
        .rel _ _ (.inr (isotopic_iff_equivalent.1 (mk_eq_mk_iff.1 h)))
      intro a b h
      induction h with
      | rel a b h =>
        rintro γ γ' rfl rfl
        obtain ⟨δ, δ', T, h1, h2, ht, hst, hs, hk, h⟩ := h
        exact .trans _ _ _ (hiso h1.symm) (.trans _ _ _
          (.rel _ _ (.inl ⟨T, δ'.toStringLink, ht, hst, hs, hk, h, .refl _⟩)) (hiso h2))
      | refl a => exact fun γ γ' h h' => hiso (h.trans h'.symm)
      | symm a b _ ih => exact fun γ γ' h h' => .symm _ _ (ih γ' γ h' h)
      | trans a b c _ _ ih ih' =>
        intro γ γ' h h'
        obtain ⟨δ, hδ⟩ := exists_mk_eq b
        exact .trans _ _ _ (ih γ δ h hδ) (ih' δ γ' hδ h')
    exact fun h => key _ _ h γ γ' rfl rfl
  · have key : ∀ A B : StringLink I fun i => (x i : S),
        A.SimpleCEquivalent (o.prod (.icc 0 1)) k B → ∀ γ γ' : VerticalStringLink I x,
          A.Equivalent γ.toStringLink → B.Equivalent γ'.toStringLink →
            cEquiv o x k (mk γ) (mk γ') := by
      have hiso : ∀ {γ γ' : VerticalStringLink I x}, γ.toStringLink.Equivalent γ'.toStringLink →
          cEquiv o x k (mk γ) (mk γ') := fun h =>
        mk_eq_mk (isotopic_iff_equivalent.2 h) ▸ (cEquiv o x k).refl _
      intro A B h
      induction h with
      | rel A B h =>
        intro γ γ' hA hB
        rcases h with h | h
        · obtain ⟨T, η, ht, hst, hs, hk, ⟨f, hf, hη, -⟩, he⟩ := isSimpleCMove_of_equivalent h hA
          obtain ⟨δ, h, hδ⟩ := γ.exists_isSurgery_of_isSurgeryMap hf
          obtain rfl : δ.toStringLink = η :=
            Link.ext (fun i t => (hδ i t).trans (hη i t).symm) fun j => j.elim0
          exact (cEquiv o x k).trans (.rel _ _ ⟨γ, δ, T, rfl, rfl, ht, hst, hs, hk, h⟩)
            (hiso (he.trans hB))
        · exact hiso (hA.symm.trans (h.trans hB))
      | refl A => exact fun γ γ' h h' => hiso (h.symm.trans h')
      | symm A B _ ih => exact fun γ γ' h h' => (cEquiv o x k).symm (ih γ' γ h' h)
      | trans A B C _ _ ih ih' =>
        intro γ γ' h h'
        obtain ⟨δ, hδ⟩ := exists_equivalent_toStringLink B
        exact (cEquiv o x k).trans (ih γ δ h hδ) (ih' δ γ' hδ h')
    exact fun h => key _ _ h γ γ' (.refl _) (.refl _)

/-- Joining string links by simple moves does not depend on the model. -/
theorem simpleCEquivalent_spaceLink_iff {y : Fin n → S} {γ γ' : StringLink I y} :
    (spaceLink γ).SimpleCEquivalent (spaceOrientation o) k (spaceLink γ') ↔
      γ.SimpleCEquivalent (o.prod (.icc 0 1)) k γ' :=
  ⟨fun h => simpleCEquivalent_mapDiffeomorph h (spaceModel I S).symm (fun _ => rfl)
      (preserves_spaceModel_symm o) (preserves_spaceModel o),
    fun h => simpleCEquivalent_mapDiffeomorph h (spaceModel I S) (fun _ => rfl)
      (preserves_spaceModel o) (preserves_spaceModel_symm o)⟩

/-- **Equivalence of classes is made of braids of trees.** -/
theorem cEquiv_mk_iff_isCkEquivalent (hk : 1 ≤ k) {γ γ' : VerticalStringLink I x} :
    cEquiv o x k (mk γ) (mk γ') ↔ (spaceLink γ.toStringLink).toProperLink.IsCkEquivalent
      (spaceOrientation o).toOther k (spaceLink γ'.toStringLink).toProperLink := by
  rw [cEquiv_mk_iff, ← simpleCEquivalent_spaceLink_iff, simpleCEquivalent_iff_isCkEquivalent hk]

/-- **`C_l`-equivalent classes are `C_k`-equivalent** when `1 ≤ k ≤ l`. -/
theorem cEquiv_le (hk : 1 ≤ k) (hkl : k ≤ l) : cEquiv o x l ≤ cEquiv o x k := fun a b h => by
  obtain ⟨γ, rfl⟩ := exists_mk_eq a
  obtain ⟨γ', rfl⟩ := exists_mk_eq b
  induction l, hkl using Nat.le_induction with
  | base => exact h
  | succ l hkl ih =>
    exact ih ((cEquiv_mk_iff_isCkEquivalent (hk.trans hkl)).2
      (Canon.BraidWord.isCkEquivalent_of_succ ((cEquiv_mk_iff_isCkEquivalent (by omega)).1 h)))

end Links5
