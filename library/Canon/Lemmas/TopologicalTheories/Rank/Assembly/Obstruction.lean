/-
No tower with a copy of one sign bounds together with a solution of the next level.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Assembly.ClosedModel
import Canon.Lemmas.TopologicalTheories.Rank.Assembly.Contradiction
import Canon.Lemmas.TopologicalFour.LTwoSignature.Gauge

/-!
# The obstruction

In the closed model the bases of the chains of a tower lie `n` terms deep.  When the depth step
holds for the supported families that the bases and the solution give, their meridians lie no
deeper, which the signature forbids for a knot whose copies all have one sign.

## Main definitions

* `FarTopology.Rank.HasFamilies z n e`: supported families of a piece for all the steps.
* `FarTopology.Rank.HasBaseClasses n`: the classes that bases and a solution give in a model.

## Main results

* `FarTopology.Rank.false_of_closedModel`: the obstruction in a given model.
-/

open CategoryTheory AlgebraicTopology GroupRing TopologicalFour TopologicalFour.LTwo
open TopologicalFour.InfiniteRank TopManifold TopManifold.IsEquivariantL2Signature
open TopManifold.IsRhoInvariant

noncomputable section

namespace FarTopology.Rank

/-- The piece `e` has supported families for the systems of the quotients of the fundamental
group by the rational derived terms up to the index `n`. -/
def HasFamilies {Y : Type} [TopologicalSpace Y] (z : singularChain Y 4) (n : ℕ) {P : Type}
    [TopologicalSpace P] (e : C(P, Y)) : Prop :=
  ∀ t < n, ∀ (y : Y) (a : singularCochain Y
      (FundamentalGroup Y y ⧸ rationalDerivedSeries (FundamentalGroup Y y) (t + 1)) 1),
    IsGroupCocycle a → InducesHom a y (QuotientGroup.mk' _) → HasSupportedFamily e z a

/-- In a closed model over a boundary with infinite cyclic first homology, base pieces in the
tower that lie `n` terms deep with disjoint interiors and carry its second homology give, with a
solution of level `n.5`, the classes of the signature argument and the supported families
of every piece that holds or misses each of them. -/
def HasBaseClasses (n : ℕ) : Prop :=
  ∀ {Y M V W : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [PathConnectedSpace Y] [TopologicalSpace M] [TopologicalSpace V]
    [TopologicalSpace W] {iV : C(M, V)} {iW : C(M, W)} {zV : singularChain V 4}
    {zW : singularChain W 4} (S : ClosedModel iV iW zV zW Y),
    TopManifold.IsSolution (2 * n + 1) iV → IsRelativeFundamentalCycle zV → PathConnectedSpace M →
    (∃ m : M, Nonempty (Abelianization (FundamentalGroup M m) ≃* Multiplicative ℤ)) →
    ∀ {N : ℕ} (w : Fin N → ℕ) (s : Fin N → ℤ) (M₀ P₀ : Fin N → Type)
      [∀ x, TopologicalSpace (M₀ x)] [∀ x, TopologicalSpace (P₀ x)]
      (i₀ : ∀ x, C(M₀ x, P₀ x)) (z₀ : ∀ x, singularChain (P₀ x) 4) (e₀ : ∀ x, C(P₀ x, Y))
      (μ₀ : ∀ x, C(Circle, M₀ x)),
      (∀ x, IsBase (w x) (i₀ x) (z₀ x) ∧ IsPiece (e₀ x) ∧ Agrees (e₀ x) (s x) (z₀ x) S.z ∧
        Generates (μ₀ x) ∧ e₀ x '' (boundary 4 (P₀ x))ᶜ ⊆ S.eW '' (boundary 4 W)ᶜ ∧
        ∀ p g, FundamentalGroup.map (e₀ x) p g ∈
          rationalDerivedSeries (FundamentalGroup Y (e₀ x p)) n) →
      (∀ x, s x = 1 ∨ s x = -1) →
      (∀ x x', x ≠ x' →
        Disjoint (e₀ x '' (boundary 4 (P₀ x))ᶜ) (e₀ x' '' (boundary 4 (P₀ x'))ᶜ)) →
      Module.finrank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)) = 2 * N →
      (∃ k, HasClasses S.z n k w s fun x => ((e₀ x).comp (i₀ x)).comp (μ₀ x)) ∧
      ∀ (P : Type) [TopologicalSpace P] (e : C(P, Y)), IsPiece e →
        Set.range e ⊆ Set.range S.eW →
        (∀ x, e₀ x '' (boundary 4 (P₀ x))ᶜ ⊆ e '' (boundary 4 P)ᶜ ∨
          Disjoint (e₀ x '' (boundary 4 (P₀ x))ᶜ) (Set.range e)) →
        HasFamilies S.z n e

/-- **The obstruction in a closed model.** The copies of the knot of no copy have all one sign. -/
theorem false_of_closedModel {n : ℕ} {Y M V W : Type} [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [PathConnectedSpace Y] [TopologicalSpace M]
    [TopologicalSpace V] [TopologicalSpace W] {iV : C(M, V)} {iW : C(M, W)}
    {zV : singularChain V 4} {zW : singularChain W 4} (S : ClosedModel iV iW zV zW Y)
    (hV : TopManifold.IsSolution (2 * n + 1) iV) (hzV : IsRelativeFundamentalCycle zV)
    [PathConnectedSpace M]
    (hM : ∃ m : M, Nonempty (Abelianization (FundamentalGroup M m) ≃* Multiplicative ℤ)) {N : ℕ}
    {j : Fin N → ℕ} {s : Fin N → ℤ} (hW : IsTower n (fun x => basePrime (j x)) s iW zW)
    (hs : ∀ x, s x = 1 ∨ s x = -1) (hclassesOf : HasBaseClasses n)
    (hstep : HasDepthStep S.z n fun e => HasFamilies S.z n e)
    (hclosed : ∀ (Γ : Type) [Group Γ], Group.IsPolyTorsionFreeAbelian Γ →
      ∀ a : singularCochain Y Γ 1, IsGroupCocycle a →
      ∃ σ, HasPairingSignature (Rho.cocyclePairing a S.z ∅) σ ∧
        HasPairingSignature (Rho.cocyclePairing (fun _ => (1 : Γ)) S.z ∅) σ)
    (hcocycle : ∀ {Γ : Type} [Group Γ] (y : Y) (φ : FundamentalGroup Y y →* Γ),
      ∃ a : singularCochain Y Γ 1, IsGroupCocycle a ∧ InducesHom a y φ)
    (x₀ : Fin N) (hsame : ∀ x, j x = j x₀ → s x = s x₀) : False := by
  obtain ⟨-, -, hrank, M', P, tM, tP, i', z', e, μ, hx, hdisj⟩ := hW
  have hpiece : ∀ x, IsPiece (S.eW.comp (e x)) := fun x => S.isPiece_eW.comp (hx x).2.1
  have hne : ∀ x, S.sW * s x ≠ 0 := fun x => by
    rcases S.sW_unit with h | h <;> rcases hs x with h' | h' <;> rw [h, h'] <;> decide
  choose M₀ P₀ tM₀ tP₀ i₀ z₀ e₀ μ₀ hbase he₀ hag₀ hμ₀ hr₀ hint₀ hdepth using fun x =>
    exists_base_of_chain hstep (basePrime (j x)) n (hx x).1 (hpiece x) (hne x)
      (S.agrees_eW.comp S.isPiece_eW (hx x).2.1 (hx x).2.2.2.1) (hx x).2.2.1
  have hdeep : ∀ x p g, FundamentalGroup.map (e₀ x) p g ∈
      rationalDerivedSeries (FundamentalGroup Y (e₀ x p)) n := fun x p g => by
    have h := (hdepth x 0 fun _ _ => Subgroup.mem_top _).1 p g
    rwa [zero_add] at h
  have hbetween : ∀ x x', x ≠ x' →
      Disjoint (e₀ x '' (boundary 4 (P₀ x))ᶜ) (Set.range (S.eW.comp (e x'))) := by
    refine fun x x' hne' => Set.disjoint_left.2 fun q hq => ?_
    rintro ⟨p, rfl⟩
    obtain ⟨p', hp', hpq⟩ := hint₀ x hq
    exact Set.disjoint_left.1 (hdisj x' x hne'.symm) ⟨p, rfl⟩
      ⟨p', hp', S.isPiece_eW.1.injective hpq⟩
  have hs' : ∀ x, S.sW * s x = 1 ∨ S.sW * s x = -1 := fun x => by
    rcases S.sW_unit with h | h <;> rcases hs x with h' | h' <;> rw [h, h'] <;> decide
  obtain ⟨⟨k, hclasses⟩, hfam⟩ := hclassesOf S hV hzV inferInstance hM (fun x => basePrime (j x))
    (fun x => S.sW * s x) M₀ P₀ i₀ z₀ e₀ μ₀
    (fun x => ⟨hbase x, he₀ x, hag₀ x, hμ₀ x,
      (hint₀ x).trans fun q ⟨p, hp, hpq⟩ => ⟨e x p, (hx x).2.1.2.1 hp, hpq⟩, hdeep x⟩)
    hs'
    (fun x x' h => (hbetween x x' h).mono_right ((hint₀ x').trans (Set.image_subset_range _ _)))
    hrank
  have hdie := loopIn_of_hasClasses S.isLocallyGenerating.1 hclosed hcocycle j hclasses hs' x₀
    fun x h => by rw [hsame x h]
  have hout := (hdepth x₀ 0 fun _ _ => Subgroup.mem_top _).2 (by omega) (fun {P'} _ e' he' h h' =>
    hfam P' e' he' (h'.trans fun q ⟨p, hp⟩ => ⟨e x₀ p, hp⟩) fun x => ?_)
    (S.notLoopIn_one _ (hx x₀).2.2.2.2)
  · rw [zero_add] at hout
    exact hout hdie
  · rcases eq_or_ne x x₀ with rfl | hne'
    · exact Or.inl h
    · exact Or.inr ((hbetween x x₀ hne').mono_right h')

end FarTopology.Rank

end
