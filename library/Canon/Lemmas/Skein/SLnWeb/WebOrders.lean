/-
The cyclic orders of the half-edges of a web do not depend on its parametrisation.
-/
import Canon.Lemmas.Jacobi.BandEndPerm
import Canon.Lemmas.Skein.SLnWeb.HalfEdgeOrder
import Canon.Lemmas.Skein.SLnWebs.Parametrisation

/-!
# Cyclic orders as a part of a web

The half-edges of a parametrised web have names, and so have their cyclic orders.  Without a
parametrisation a half-edge is a vertex with an edge that ends there.

## Main definitions

* `Skein.webHalfEdge e x`: a half-edge without its name.
* `Skein.webOrders e τ`: the cyclic orders of the half-edges, without their names.

## Main results

* `Skein.IsLooseWebParam.isWebParam_of_frames_eq`: whether half-edges leave in different directions
  does not depend on the parametrisation.
* `Skein.IsWebParam.webOrders_eq`: nor does the cyclic order in which they leave.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n nC nE nC' nE' : ℕ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {c' : Fin nC' → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e' : Fin nE' → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- Two directions that differ modulo one of two framings differ modulo the other one. -/
theorem ne_smul_add_of_ne {W : Type*} [AddCommGroup W] [Module ℝ W] {v₁ v₂ w w' : W}
    {b₁ b₂ r₁ r₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (h₁ : w = b₁ • w' + r₁ • v₁)
    (h₂ : w = b₂ • w' + r₂ • v₂) (hlin : LinearIndependent ℝ ![v₁, w'])
    (hne : ∀ a r : ℝ, 0 < a → v₂ ≠ a • v₁ + r • w') {a r : ℝ} (ha : 0 < a) :
    v₂ ≠ a • v₁ + r • w := fun h => by
  have h3 : (r₂ * (a + r * r₁) - r₁) • v₁ + (r₂ * (r * b₁) - (b₁ - b₂)) • w' = 0 := by
    have h4 : r₂ • v₂ = r₁ • v₁ + (b₁ - b₂) • w' := by
      rw [sub_smul, ← add_sub_assoc, add_comm (r₁ • v₁), ← h₁, h₂, add_sub_cancel_left]
    have h5 : r₂ • v₂ = r₂ • (a • v₁ + r • (b₁ • w' + r₁ • v₁)) := by rw [← h₁, ← h]
    rw [← sub_eq_zero.2 (h5.symm.trans h4)]
    module
  have h4 := (LinearIndependent.pair_iff.1 hlin _ _ h3).2
  have h5 : 0 < 1 - r * r₂ := by
    by_contra hn
    nlinarith
  refine hne (a / (1 - r * r₂)) (r * b₂ / (1 - r * r₂)) (div_pos ha h5) ?_
  refine smul_right_injective W h5.ne' ?_
  show (1 - r * r₂) • v₂ = (1 - r * r₂) • ((a / (1 - r * r₂)) • v₁ + (r * b₂ / (1 - r * r₂)) • w')
  rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h5.ne', mul_div_cancel₀ _ h5.ne', sub_smul,
    one_smul]
  nth_rw 1 [h]
  rw [h₂]
  module

/-- **A loose web with the framed points and the vertices of a web of the library is a web of the
library**: the directions at a vertex are the same, and there are as many as half-edges. -/
theorem IsLooseWebParam.isWebParam_of_frames_eq (h : IsLooseWebParam n c e)
    (h' : IsWebParam n c' e') (hf : webFrames c e = webFrames c' e')
    (hv : webVertices e = webVertices e') : IsWebParam n c e := by
  have ht : ∀ b, endTime b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [endTime]
  refine isWebParam_iff_isLooseWebParam.2 ⟨h, fun x hx y hxy hyx => ?_⟩
  obtain ⟨-, z₀, hz₀⟩ : (endFrame e x).proj ∈ webVertices e' := hv ▸ ⟨hx, x, rfl⟩
  -- a half-edge of the other web in the direction of every half-edge
  have hg : ∀ z : {z // (endFrame e z).proj = (endFrame e x).proj},
      ∃ z' : {z' // (endFrame e' z').proj = (endFrame e x).proj}, ∃ a b r : ℝ, 0 < a ∧ 0 < b ∧
        endVelocity e z.1 = a • endVelocity e' z'.1 ∧
          endFraming e z.1 = b • endFraming e' z'.1 + r • endVelocity e' z'.1 := fun z => by
    obtain ⟨z', a, b, r, hz', ha, hb, hv, hw⟩ := h'.frame_of_end
      (hf ▸ edge_mem_webFrames (c := c) z.1.1 (ht z.1.2)) z₀ (z.2.trans hz₀.symm)
    exact ⟨⟨z', hz'.trans hz₀⟩, a, b, r, ha, hb, hv, hw⟩
  choose g a b r ha hb hgv hgw using hg
  -- two half-edges of the other web at the vertex do not leave in the same direction
  have hne : ∀ z y : {z // (endFrame e' z).proj = (endFrame e x).proj}, y ≠ z → ∀ a r : ℝ, 0 < a →
      endVelocity e' y.1 ≠ a • endVelocity e' z.1 + r • endFraming e' z.1 := fun z y hyz =>
    (((h'.2.2.2.2.2.2.2 z.1 (by rwa [z.2])).2 y.1 (y.2.trans z.2.symm)).2.2).resolve_left
      fun h1 => hyz (Subtype.ext h1)
  have hsurj : Function.Surjective g := fun z' => by
    have h1 := hf.superset (edge_mem_webFrames (c := c') z'.1.1 (ht z'.1.2))
    rcases h1 with h1 | h1 <;> obtain ⟨k, t, htk, d, _, _, hd, -, h2⟩ := mem_iUnion.1 h1
    · exact absurd ((congrArg Sigma.fst h2).symm.trans z'.2) (h.2.2.2.1 k x.1 t _ (ht x.2))
    · have h3 : (e k t).proj = (endFrame e x).proj := (congrArg Sigma.fst h2).symm.trans z'.2
      obtain ⟨i, hi⟩ : ∃ i, endTime i = t := by
        rcases h.2.2.2.2.1 k x.1 t htk _ (ht x.2) h3 with ⟨-, h4⟩ | ⟨h4 | h4, -⟩
        exacts [⟨x.2, h4.symm⟩, ⟨false, h4.symm⟩, ⟨true, h4.symm⟩]
      subst hi
      have h4 : endVelocity e' z'.1 = d • endVelocity e (k, i) := by
        have h5 : ∀ {P Q : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}, P = Q →
            (show E × ℝ from P.2.1) = Q.2.1 := fun h => by rw [h]
        exact h5 h2
      refine ⟨⟨(k, i), h3⟩, by_contra fun hn => ?_⟩
      refine hne (g ⟨(k, i), h3⟩) z' (Ne.symm hn) (d * a ⟨(k, i), h3⟩) 0 (mul_pos hd (ha _)) ?_
      rw [h4, hgv ⟨(k, i), h3⟩, smul_smul, zero_smul, add_zero]
  have hinj : Function.Injective g := by
    refine (hsurj.bijective_of_nat_card_le ?_).1
    have h1 := (h.2.2.2.2.2.2.2 x hx).1
    have h2 := (h'.2.2.2.2.2.2.2 z₀ (by rwa [hz₀])).1
    rw [hz₀] at h2
    exact (h1.trans h2.symm).le
  intro a₀ r₀ ha₀ h0
  have hw := hgw ⟨y, hxy⟩
  have h1 : endFraming e y = endFraming e x := by
    unfold endFraming
    rw [((h.2.2.2.2.2.2.2 x hx).2 y hxy).2]
  have h2 : endFraming e' (g ⟨y, hxy⟩).1 = endFraming e' (g ⟨x, rfl⟩).1 := by
    unfold endFraming
    rw [((h'.2.2.2.2.2.2.2 (g ⟨x, rfl⟩).1 (by rwa [(g ⟨x, rfl⟩).2])).2 (g ⟨y, hxy⟩).1
      ((g ⟨y, hxy⟩).2.trans (g ⟨x, rfl⟩).2.symm)).2.1]
  rw [h1, h2] at hw
  refine ne_smul_add_of_ne (hb ⟨x, rfl⟩) (hb ⟨y, hxy⟩) (hgw ⟨x, rfl⟩) hw
    ((h'.2.1 _).1.2.2 _ (ht _)) (hne _ _ (hinj.ne fun h3 => hyx (congrArg Subtype.val h3)))
    (mul_pos (inv_pos.2 (ha ⟨y, hxy⟩)) (mul_pos ha₀ (ha ⟨x, rfl⟩)))
    (r := (a ⟨y, hxy⟩)⁻¹ * r₀) ?_
  rw [mul_smul, mul_smul, mul_smul, ← smul_add, eq_inv_smul_iff₀ (ha _).ne', ← hgv, ← hgv]
  exact h0

variable [FiniteDimensional ℝ E] {o : Manifold.Orientation I S}

/-- The half-edge `x` of the edges `e` without its name: its end, and the points of its edge. -/
def webHalfEdge (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (x : Fin nE × Bool) :
    (S × ℝ) × Set (S × ℝ) :=
  ((endFrame e x).proj, (fun t => (e x.1 t).proj) '' Icc 0 1)

/-- The cyclic orders `τ` of the half-edges at the vertices of the edges `e`, without the names of
the half-edges: the pairs of a half-edge and the next one. -/
def webOrders (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (τ : Equiv.Perm (Fin nE × Bool)) :
    Set (((S × ℝ) × Set (S × ℝ)) × ((S × ℝ) × Set (S × ℝ))) :=
  range fun x => (webHalfEdge e x, webHalfEdge e (τ x))

/-- Positive multiples of two vectors form a positive basis with a positive multiple of a third one,
to which a multiple of the first one may be added. -/
theorem isPositiveBasis_smul {p : S × ℝ} {a b w : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p} {r s t q : ℝ}
    (h : (thickenedOrientation o).IsPositiveBasis ![a, b, w]) (hr : 0 < r) (hs : 0 < s)
    (ht : 0 < t) : (thickenedOrientation o).IsPositiveBasis ![r • a, s • b, t • w + q • a] := by
  obtain ⟨c, hk, ho, hc⟩ := h
  have hcp : (thickenedOrientation o).IsPositiveBasis c := ⟨c, hk, ho, rfl⟩
  have h0 : a = c 0 := by rw [hc]; rfl
  have h1 : b = c 1 := by rw [hc]; rfl
  have h2 : w = c 2 := by rw [hc]; rfl
  rw [hcp.iff_det_pos, h0, h1, h2, Module.Basis.det_apply, Matrix.det_fin_three]
  simp [Module.Basis.toMatrix_apply]
  positivity

/-- **The cyclic orders of a web do not depend on the parametrisation.** Two parametrisations of a
web of the library have the same cyclic orders if the half-edges leave counterclockwise in them. -/
theorem IsWebParam.webOrders_eq [T2Space S] (hE : Module.finrank ℝ E = 2) (h : IsWebParam n c e)
    (h' : IsWebParam n c' e') (hf : webFrames c e = webFrames c' e')
    (hv : webVertices e = webVertices e') {τ : Equiv.Perm (Fin nE × Bool)}
    {τ' : Equiv.Perm (Fin nE' × Bool)} (hτ : IsCounterclockwise o e τ)
    (hτ' : IsCounterclockwise o e' τ') : webOrders e τ = webOrders e' τ' := by
  obtain ⟨-, ρ, -, hρ, hend⟩ := h.exists_reparametrisation h' hf hv
  let ρ' : Fin nE × Bool ≃ Fin nE' × Bool := ρ.prodCongr (Equiv.refl Bool)
  have hhalf : ∀ x, webHalfEdge e' (ρ' x) = webHalfEdge e x := fun x => by
    obtain ⟨φ, h1, -⟩ := hρ x.1
    refine Prod.ext (hend x) (Subset.antisymm ?_ ?_)
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨r, hr, rfl⟩ := h1.2.1.2 ht
      exact ⟨r, hr, (h1.2.2.2.1 r hr).1.symm⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨φ t, h1.2.1.1 ht, (h1.2.2.2.1 t ht).1⟩
  have hvel : ∀ x, ∃ a b r : ℝ, 0 < a ∧ 0 < b ∧ endVelocity e' (ρ' x) = a • endVelocity e x ∧
      endFraming e' (ρ' x) = b • endFraming e x + r • endVelocity e x := fun x => by
    obtain ⟨φ, h1, h2, h3⟩ := hρ x.1
    have ht : endTime x.2 ∈ Icc (0 : ℝ) 1 := by cases x.2 <;> simp [endTime]
    have hφ : φ (endTime x.2) = endTime x.2 := by cases x.2 <;> simp [endTime, h2, h3]
    obtain ⟨b, r, -, -, hb⟩ := h1.2.2.2.2
    have h4 := (h1.2.2.2.1 _ ht).2
    have h5 := hb _ ht
    rw [hφ] at h4 h5
    exact ⟨(derivWithin φ (Icc 0 1) (endTime x.2))⁻¹, b _, r _, inv_pos.2 (h1.2.2.1 _ ht), h5.1,
      (eq_inv_smul_iff₀ (h1.2.2.1 _ ht).ne').2 h4.symm, h5.2⟩
  have hleft : ∀ {x y}, IsLeftOf o e y x → IsLeftOf o e' (ρ' y) (ρ' x) := fun {x y} hl => by
    obtain ⟨a, b, r, ha, hb, hx, hw⟩ := hvel x
    obtain ⟨a', -, -, ha', -, hy, -⟩ := hvel y
    have key : ∀ p, p = (endFrame e x).proj → (thickenedOrientation o).IsPositiveBasis (x := p)
        ![a • endVelocity e x, a' • endVelocity e y, b • endFraming e x + r • endVelocity e x] := by
      rintro _ rfl
      exact isPositiveBasis_smul hl ha ha' hb
    unfold IsLeftOf
    rw [hx, hy, hw]
    exact key _ (hend x)
  have hτρ : ∀ x, ρ'.permCongr τ (ρ' x) = ρ' (τ x) := fun x => by
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  have h1 : IsCounterclockwise o e' (ρ'.permCongr τ) := by
    refine (h'.isCounterclockwise_iff hE (ρ'.surjective.forall₂.2 fun x y => ?_)).2
      (ρ'.surjective.forall₂.2 fun x y hxy hyx hyτ => ?_)
    · rw [Equiv.Perm.sameCycle_permCongr, hτ.1]
      exact (Eq.congr (hend x) (hend y)).symm
    · rw [hτρ] at hyτ ⊢
      exact ((h.isCounterclockwise_iff hE hτ.1).1 hτ x y ((hend y).symm.trans (hxy.trans (hend x)))
        (ne_of_apply_ne _ hyx) (ne_of_apply_ne _ hyτ)).imp (And.imp hleft hleft)
          (Or.imp (And.imp hleft hleft) (And.imp hleft hleft))
  rw [← h'.isCounterclockwise_unique hE h1 hτ']
  refine Eq.trans (congrArg range (funext fun x => ?_)) (ρ'.surjective.range_comp fun x =>
    (webHalfEdge e' x, webHalfEdge e' (ρ'.permCongr τ x)))
  rw [Function.comp_apply, hτρ, hhalf, hhalf]

end Skein

end
