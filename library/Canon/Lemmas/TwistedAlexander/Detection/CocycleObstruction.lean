/-
A group acting on a tree with one edge orbit: torsion twisted modules force equal finite images
of the stabilisers of an edge and of its ends.
-/
import Canon.Lemmas.TwistedAlexander.Detection.PrincipalCocycle
import Canon.Lemmas.TwistedAlexander.Regular
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The finite images of edge and vertex stabilisers

Let a group `π` act transitively on the vertices and on the edges of a connected graph without
cycles, given by two end maps, so that the stabilisers lie in the kernel of `φ : π → ℤ`, and let
`α : π → G` be a homomorphism to a finite group.  An equivariant function on the edges with values
in functions from `G` to the rational functions is the difference of a function on the vertices,
which gives a crossed homomorphism.  If a non-zero Laurent polynomial annihilates the first
homology with coefficients in `ℤ[G][t^{±1}]`, the crossed homomorphism is principal and the
function on the vertices may be taken equivariant.  Comparing dimensions, `α` has the same image
on the stabiliser of an edge and on those of its ends.

* `TwistedAlexanderB.map_stabilizer_eq_of_smul_eq_zero`: the images agree.
* `TwistedAlexanderB.stabilizer_le_ker_of_smul_eq_zero`: for the trivial group, vertex stabilisers
  lie in the kernel of `φ` if edge stabilisers do.
-/

open scoped LaurentPolynomial
open MulAction Finsupp

noncomputable section

namespace TwistedAlexanderB

variable {π G : Type} [Group π] [Group G]

/-- The translations of functions on `G` with values in the rational functions that are dual to
the action of `π` on the free module on `G`. -/
private def translate (φ : π →* Multiplicative ℤ) (α : π →* G) (g : π) :
    (G → FractionRing ℤ[T;T⁻¹]) →ₗ[FractionRing ℤ[T;T⁻¹]] (G → FractionRing ℤ[T;T⁻¹]) where
  toFun w x := algebraMap ℤ[T;T⁻¹] _ (LaurentPolynomial.T (φ g⁻¹).toAdd) * w ((α g)⁻¹ * x)
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' c _ := funext fun _ => mul_left_comm _ c _

variable (φ : π →* Multiplicative ℤ) (α : π →* G)

private theorem translate_apply (g : π) (w : G → FractionRing ℤ[T;T⁻¹]) (x : G) :
    translate φ α g w x =
      algebraMap ℤ[T;T⁻¹] _ (LaurentPolynomial.T (φ g⁻¹).toAdd) * w ((α g)⁻¹ * x) :=
  rfl

private theorem translate_one (w : G → FractionRing ℤ[T;T⁻¹]) : translate φ α 1 w = w := by
  funext x
  simp [translate_apply]

private theorem translate_mul (g h : π) (w : G → FractionRing ℤ[T;T⁻¹]) :
    translate φ α (g * h) w = translate φ α g (translate φ α h w) := by
  funext x
  simp only [translate_apply, mul_inv_rev, map_mul, toAdd_mul, LaurentPolynomial.T_add,
    mul_assoc, mul_left_comm]

private theorem linearCombination_translate (g : π) (w : G → FractionRing ℤ[T;T⁻¹]) :
    linearCombination ℤ[T;T⁻¹] (translate φ α g w) =
      (linearCombination ℤ[T;T⁻¹] w).comp (regularRep ℤ φ α g⁻¹) := by
  refine Finsupp.lhom_ext fun x p => ?_
  rw [LinearMap.comp_apply, regularRep_single, linearCombination_single,
    linearCombination_single, translate_apply, map_inv α, Algebra.smul_def, Algebra.smul_def,
    map_mul]
  ring

/-- The functions fixed by the translations by `S`. -/
private def fixedFunctions (S : Subgroup π) :
    Submodule (FractionRing ℤ[T;T⁻¹]) (G → FractionRing ℤ[T;T⁻¹]) :=
  ⨅ s : S, LinearMap.ker (translate φ α s - LinearMap.id)

private theorem mem_fixedFunctions {S : Subgroup π} {w : G → FractionRing ℤ[T;T⁻¹]} :
    w ∈ fixedFunctions φ α S ↔ ∀ s ∈ S, translate φ α s w = w := by
  simp [fixedFunctions, Submodule.mem_iInf, sub_eq_zero]

private theorem finrank_fixedFunctions [Finite G] {S : Subgroup π} (hS : S ≤ φ.ker) :
    Module.finrank (FractionRing ℤ[T;T⁻¹]) (fixedFunctions φ α S) = (S.map α).index := by
  classical
  let Q := Quotient (QuotientGroup.rightRel (S.map α))
  let e : (Q → FractionRing ℤ[T;T⁻¹]) →ₗ[FractionRing ℤ[T;T⁻¹]] (G → FractionRing ℤ[T;T⁻¹]) :=
    LinearMap.funLeft _ _ (Quotient.mk _)
  have hT : ∀ s ∈ S, ∀ (w : G → FractionRing ℤ[T;T⁻¹]) x,
      translate φ α s w x = w ((α s)⁻¹ * x) := fun s hs w x => by
    have h : φ s⁻¹ = 1 := MonoidHom.mem_ker.1 (hS (inv_mem hs))
    rw [translate_apply, h, toAdd_one, LaurentPolynomial.T_zero, map_one, one_mul]
  have hrange : LinearMap.range e = fixedFunctions φ α S := by
    ext w
    rw [mem_fixedFunctions]
    constructor
    · rintro ⟨v, rfl⟩ s hs
      funext x
      rw [hT s hs]
      exact congrArg v (Quotient.sound (QuotientGroup.rightRel_apply.2
        (by simpa [mul_assoc] using Subgroup.mem_map_of_mem α hs)))
    · intro hw
      refine ⟨Quotient.lift w fun a b hab => ?_, rfl⟩
      obtain ⟨s, hs, hsa⟩ := Subgroup.mem_map.1 (QuotientGroup.rightRel_apply.1 hab)
      rw [← congrFun (hw s hs) b, hT s hs, hsa, mul_inv_rev, inv_inv, mul_assoc,
        inv_mul_cancel, mul_one]
  have : Finite Q := Quotient.finite _
  have : Fintype Q := Fintype.ofFinite Q
  rw [← hrange, LinearMap.finrank_range_of_inj (LinearMap.funLeft_injective_of_surjective _ _ _
    Quotient.mk_surjective), Module.finrank_pi, Subgroup.index,
    ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel _)

variable {V E : Type*} [MulAction π V] [MulAction π E] (s t : E → V)

/-- An equivariant function on the edges that is fixed by the stabiliser of one edge is, at that
edge, the difference of two translates of a function fixed by the stabiliser of a vertex. -/
private theorem fixedFunctions_le_range [Finite G]
    (hs : ∀ (g : π) e, s (g • e) = g • s e) (ht : ∀ (g : π) e, t (g • e) = g • t e)
    (hpot : ∀ F : E → G → FractionRing ℤ[T;T⁻¹],
      ∃ P : V → G → FractionRing ℤ[T;T⁻¹], ∀ e, P (t e) - P (s e) = F e)
    (hconn : ∀ A : Set V, (∀ e, s e ∈ A ↔ t e ∈ A) → ∀ v ∈ A, ∀ w, w ∈ A)
    (hE : ∀ e f : E, ∃ g : π, g • e = f) {r : ℤ[T;T⁻¹]} (hr : r ≠ 0)
    (hH : ∀ x : groupHomology (Rep.of (regularRep ℤ φ α)) 1, r • x = 0) (e₀ : E) (v₀ : V)
    {h₀ h₁ : π} (hh₀ : h₀ • v₀ = s e₀) (hh₁ : h₁ • v₀ = t e₀) :
    fixedFunctions φ α (stabilizer π e₀) ≤ LinearMap.range
      ((translate φ α h₁ - translate φ α h₀).domRestrict
        (fixedFunctions φ α (stabilizer π v₀))) := by
  classical
  intro f hf
  choose γ hγ using fun e => hE e₀ e
  let F : E → G → FractionRing ℤ[T;T⁻¹] := fun e => translate φ α (γ e) f
  have hF : ∀ g e, F (g • e) = translate φ α g (F e) := fun g e => by
    have hfix : (g * γ e)⁻¹ * γ (g • e) ∈ stabilizer π e₀ := by
      rw [mem_stabilizer_iff, mul_smul, hγ, inv_smul_eq_iff, mul_smul, hγ]
    have h := congrArg (translate φ α (g * γ e)) ((mem_fixedFunctions φ α).1 hf _ hfix)
    rw [← translate_mul, mul_inv_cancel_left, translate_mul φ α g] at h
    exact h
  have hF₀ : F e₀ = f := (mem_fixedFunctions φ α).1 hf _ (mem_stabilizer_iff.2 (hγ e₀))
  obtain ⟨P, hP⟩ := hpot F
  let c : π → G → FractionRing ℤ[T;T⁻¹] := fun g => translate φ α g (P v₀) - P (g • v₀)
  have hconst : ∀ g v, translate φ α g (P v) - P (g • v) = c g := by
    intro g v
    refine hconn {v | translate φ α g (P v) - P (g • v) = c g} (fun e => ?_) v₀ rfl v
    have h1 := congrArg (translate φ α g) (hP e)
    rw [map_sub, ← hF, ← hP, hs, ht] at h1
    show _ = _ ↔ _ = _
    rw [show translate φ α g (P (t e)) - P (g • t e) = translate φ α g (P (s e)) - P (g • s e)
      from sub_eq_sub_iff_sub_eq_sub.1 h1]
  have hc : ∀ g h, c (g * h) = c g + translate φ α g (c h) := fun g h => by
    have h1 := hconst g (h • v₀)
    simp only [c, mul_smul, translate_mul, map_sub] at h1 ⊢
    rw [← h1]
    abel
  obtain ⟨a, ha⟩ := groupHomology.exists_eq_comp_sub_of_smul_eq_zero
    (Rep.of (regularRep ℤ φ α)) (K := FractionRing ℤ[T;T⁻¹]) hr hH
    (fun g => linearCombination ℤ[T;T⁻¹] (c g)) fun g h => by
      refine Finsupp.lhom_ext fun x p => ?_
      have h1 := LinearMap.congr_fun (linearCombination_translate φ α g (c h)) (single x p)
      rw [LinearMap.add_apply]
      erw [← h1]
      simp only [linearCombination_single, hc, Pi.add_apply, smul_add]
  let a' : G → FractionRing ℤ[T;T⁻¹] := fun x => a (single x 1)
  have ha' : ∀ g, c g = translate φ α g a' - a' := fun g => funext fun x => by
    have h1 : linearCombination ℤ[T;T⁻¹] (c g) (single x 1) =
        a (regularRep ℤ φ α g⁻¹ (single x 1)) - a (single x 1) :=
      LinearMap.congr_fun (ha g) (single x 1)
    rw [linearCombination_single, one_smul, regularRep_single, mul_one,
      ← smul_single_one, map_smul, Algebra.smul_def, map_inv α] at h1
    exact h1
  let Q : V → G → FractionRing ℤ[T;T⁻¹] := fun v => P v - a'
  have hQ : ∀ g v, translate φ α g (Q v) = Q (g • v) := fun g v => by
    rw [show translate φ α g (Q v) = translate φ α g (P v) - translate φ α g a' from map_sub _ _ _,
      sub_eq_sub_iff_sub_eq_sub, ← ha', hconst]
  have hmem : Q v₀ ∈ fixedFunctions φ α (stabilizer π v₀) :=
    (mem_fixedFunctions φ α).2 fun g hg => by rw [hQ, mem_stabilizer_iff.1 hg]
  refine ⟨⟨Q v₀, hmem⟩, ?_⟩
  show translate φ α h₁ (Q v₀) - translate φ α h₀ (Q v₀) = f
  rw [hQ, hQ, hh₁, hh₀, ← hF₀, ← hP e₀]
  exact sub_sub_sub_cancel_right _ _ _

/-- **Torsion forces equal images.**  Vertices and edges each form one orbit, every function on
the edges is a difference along them, the graph is connected and the stabilisers lie in the
kernel of `φ`; a non-zero polynomial annihilates the twisted module.  Then the stabiliser of an
edge has the same finite image as those of its two ends. -/
theorem map_stabilizer_eq_of_smul_eq_zero [Finite G]
    (hs : ∀ (g : π) e, s (g • e) = g • s e) (ht : ∀ (g : π) e, t (g • e) = g • t e)
    (hpot : ∀ F : E → G → FractionRing ℤ[T;T⁻¹],
      ∃ P : V → G → FractionRing ℤ[T;T⁻¹], ∀ e, P (t e) - P (s e) = F e)
    (hconn : ∀ A : Set V, (∀ e, s e ∈ A ↔ t e ∈ A) → ∀ v ∈ A, ∀ w, w ∈ A)
    (hV : ∀ v w : V, ∃ g : π, g • v = w) (hE : ∀ e f : E, ∃ g : π, g • e = f)
    (hker : ∀ v : V, stabilizer π v ≤ φ.ker)
    {r : ℤ[T;T⁻¹]} (hr : r ≠ 0)
    (hH : ∀ x : groupHomology (Rep.of (regularRep ℤ φ α)) 1, r • x = 0) (e₀ : E) :
    (stabilizer π e₀).map α = (stabilizer π (s e₀)).map α ∧
      (stabilizer π e₀).map α = (stabilizer π (t e₀)).map α := by
  classical
  suffices key : ∀ v, stabilizer π e₀ ≤ stabilizer π v →
      (stabilizer π e₀).map α = (stabilizer π v).map α by
    exact ⟨key _ fun g hg => by rw [mem_stabilizer_iff] at hg ⊢; rw [← hs, hg],
      key _ fun g hg => by rw [mem_stabilizer_iff] at hg ⊢; rw [← ht, hg]⟩
  intro v₀ hv₀
  obtain ⟨h₀, hh₀⟩ := hV v₀ (s e₀)
  obtain ⟨h₁, hh₁⟩ := hV v₀ (t e₀)
  have hle := (Submodule.finrank_mono
    (fixedFunctions_le_range φ α s t hs ht hpot hconn hE hr hH e₀ v₀ hh₀ hh₁)).trans
      (LinearMap.finrank_range_le _)
  rw [finrank_fixedFunctions φ α (hker v₀), finrank_fixedFunctions φ α (hv₀.trans (hker v₀))] at hle
  refine Subgroup.eq_of_le_of_card_ge (Subgroup.map_mono hv₀) ?_
  have h1 := Subgroup.card_mul_index ((stabilizer π e₀).map α)
  have h2 := Subgroup.card_mul_index ((stabilizer π v₀).map α)
  have hpos : 0 < ((stabilizer π v₀).map α).index := Subgroup.index_ne_zero_of_finite.bot_lt
  by_contra hlt
  push Not at hlt
  exact ((Nat.mul_le_mul_left _ hle).trans_lt (Nat.mul_lt_mul_of_pos_right hlt hpos)).ne
    (h1.trans h2.symm)

/-- When a non-zero polynomial annihilates the module of the trivial group, the stabilisers of
the vertices lie in the kernel of the class as soon as those of the edges do. -/
theorem stabilizer_le_ker_of_smul_eq_zero
    (hs : ∀ (g : π) e, s (g • e) = g • s e) (ht : ∀ (g : π) e, t (g • e) = g • t e)
    (hpot : ∀ F : E → PUnit.{1} → FractionRing ℤ[T;T⁻¹],
      ∃ P : V → PUnit.{1} → FractionRing ℤ[T;T⁻¹], ∀ e, P (t e) - P (s e) = F e)
    (hconn : ∀ A : Set V, (∀ e, s e ∈ A ↔ t e ∈ A) → ∀ v ∈ A, ∀ w, w ∈ A)
    (hV : ∀ v w : V, ∃ g : π, g • v = w) (hE : ∀ e f : E, ∃ g : π, g • e = f)
    {r : ℤ[T;T⁻¹]} (hr : r ≠ 0)
    (hH : ∀ x : groupHomology (Rep.of (regularRep ℤ φ (1 : π →* PUnit.{1}))) 1, r • x = 0)
    (e₀ : E) (he₀ : stabilizer π e₀ ≤ φ.ker) (v₀ : V) : stabilizer π v₀ ≤ φ.ker := by
  intro g hg
  by_contra hne
  obtain ⟨h₀, hh₀⟩ := hV v₀ (s e₀)
  obtain ⟨h₁, hh₁⟩ := hV v₀ (t e₀)
  have hone : (fun _ => 1) ∈ fixedFunctions φ (1 : π →* PUnit.{1}) (stabilizer π e₀) :=
    (mem_fixedFunctions φ _).2 fun b hb => funext fun x => by
      have h : φ b⁻¹ = 1 := MonoidHom.mem_ker.1 (he₀ (inv_mem hb))
      rw [translate_apply, h, toAdd_one, LaurentPolynomial.T_zero, map_one, one_mul]
  obtain ⟨⟨w, hw⟩, hwd⟩ :=
    fixedFunctions_le_range φ _ s t hs ht hpot hconn hE hr hH e₀ v₀ hh₀ hh₁ hone
  have hw0 : w = 0 := by
    funext x
    have h := congrFun ((mem_fixedFunctions φ _).1 hw g hg) x
    rw [translate_apply, Subsingleton.elim ((1 : π →* PUnit.{1}) g)⁻¹ 1, one_mul] at h
    by_contra hx
    have h1 : algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])
        (LaurentPolynomial.T (φ g⁻¹).toAdd) = algebraMap _ _ 1 := by
      rw [map_one]
      exact (mul_eq_right₀ hx).1 h
    have h2 : (φ g⁻¹).toAdd = 0 := by
      have h3 := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff 0)
        (IsFractionRing.injective ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) h1)
      simpa [LaurentPolynomial.T_apply, ← LaurentPolynomial.T_zero, eq_comm] using h3
    exact hne (MonoidHom.mem_ker.2 (by simpa [map_inv] using h2))
  simp [hw0] at hwd
  exact one_ne_zero (congrFun hwd PUnit.unit).symm

end TwistedAlexanderB
