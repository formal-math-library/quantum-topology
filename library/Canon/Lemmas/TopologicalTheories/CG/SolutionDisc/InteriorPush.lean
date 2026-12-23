/-
Pushing the complement of a proper subset off the boundary.
-/
import Canon.Lemmas.TopManifold.CollarInterior
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The complement of a closed subset and its interior part

In a compact manifold bounded by a metric space the complement of a closed set deforms into its
part off the boundary: push along a collar to a height that is positive off the set, and less than
its distance from it in the collar.

## Main results

* `FarTopology.CG.exists_push_interior_compl`: the push.
* `FarTopology.CG.exists_homotopyEquiv_interior_compl`: the inclusion is a homotopy equivalence.
-/

open Set Metric Topology TopManifold
open scoped unitInterval

noncomputable section

namespace FarTopology.CG

variable {n : ℕ} [NeZero n] {Q Y : Type} [TopologicalSpace Q] {D : Set Q}

/-- The part off the boundary in the complement of `D`. -/
def interiorComplIncl (n : ℕ) [NeZero n] (D : Set Q) :
    C(↥((Subtype.val ⁻¹' D : Set ↥(boundary n Q)ᶜ)ᶜ), ↥Dᶜ) :=
  ⟨fun x => ⟨x.1.1, x.2⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

variable [CompactSpace Q] [MetricSpace Y]

/-- **A push of the complement off the boundary.**  It moves points of the boundary only off
it. -/
theorem exists_push_interior_compl (hQ : IsTopologicalManifold n Q) {e : C(Y, Q)}
    (he : IsEmbedding e) (heb : range e = boundary n Q) (hD : IsClosed D) :
    ∃ G : C(↥Dᶜ × I, ↥Dᶜ), (∀ x, G (x, 0) = x) ∧ (∀ x, (G (x, 1) : Q) ∉ boundary n Q) ∧
      ∀ x s, (G (x, s) : Q) ∈ boundary n Q → G (x, s) = x := by
  have := hQ.t2Space
  obtain ⟨c, hc, hc0, hcb, hcop⟩ := exists_boundaryCollar hQ
  let ε : Y ≃ₜ ↥(boundary n Q) := he.toHomeomorph.trans (Homeomorph.setCongr heb)
  let k : C(Y × I, Q) := ⟨fun p => c (ε p.1, p.2), by fun_prop⟩
  have hk : IsClosedEmbedding k :=
    hc.comp (ε.prodCongr (Homeomorph.refl I)).isClosedEmbedding
  have hkop : IsOpen (k '' {p | (p.2 : ℝ) < 1}) := by
    convert hcop using 1
    ext x
    exact ⟨fun ⟨p, hp, he⟩ => ⟨(ε p.1, p.2), hp, he⟩, fun ⟨p, hp, he⟩ =>
      ⟨(ε.symm p.1, p.2), hp, by rw [← he]; simp [k]⟩⟩
  -- the height
  let A : Set (Y × I) := k ⁻¹' D ∪ {p | p.2 = 1}
  have hAc : IsClosed A :=
    (hD.preimage k.continuous).union (isClosed_eq continuous_snd continuous_const)
  have hAn : ∀ y : Y, ((y, 1) : Y × I) ∈ A := fun y => Or.inr rfl
  let δ : Y → ℝ := fun y => infDist ((y, 0) : Y × I) A / 2
  have hδc : Continuous δ := ((continuous_infDist_pt A).comp (by fun_prop)).div_const 2
  have hd : ∀ (y : Y) (t : I), dist ((y, 0) : Y × I) (y, t) = (t : ℝ) := fun y t => by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Subtype.dist_eq, Real.dist_eq]
    simp [abs_of_nonneg t.2.1]
  have hδ1 : ∀ y, δ y ≤ 1 / 2 := fun y => by
    have := infDist_le_dist_of_mem (x := ((y, 0) : Y × I)) (hAn y)
    rw [hd] at this
    simp only [δ]
    have h1 : ((1 : I) : ℝ) = 1 := rfl
    linarith
  have hδ0 : ∀ y, 0 ≤ δ y := fun y => div_nonneg infDist_nonneg zero_le_two
  have hδpos : ∀ y, k (y, 0) ∉ D → 0 < δ y := fun y hy =>
    div_pos ((hAc.notMem_iff_infDist_pos ⟨_, hAn y⟩).1 fun h => h.elim hy fun h1 =>
      zero_ne_one (α := I) h1) two_pos
  have hoff : ∀ y (t : I), k (y, 0) ∉ D → (t : ℝ) ≤ δ y → k (y, t) ∉ D := fun y t hy ht hmem => by
    have h := infDist_le_dist_of_mem (x := ((y, 0) : Y × I)) (show ((y, t) : Y × I) ∈ A from
      Or.inl hmem)
    rw [hd] at h
    have := hδpos y hy
    simp only [δ] at ht this
    linarith
  -- the collar of the complement
  let Y' : Set ↥Dᶜ := Subtype.val ⁻¹' boundary n Q
  let y₀ : C(↥Y', Y) := ⟨fun y => ε.symm ⟨y.1.1, y.2⟩,
    ε.symm.continuous.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun y => y.2)⟩
  have hy₀ : ∀ y : ↥Y', k (y₀ y, 0) = y.1.1 := fun y => by simp [k, y₀, hc0]
  have hy₀D : ∀ y : ↥Y', k (y₀ y, 0) ∉ D := fun y => (hy₀ y).symm ▸ y.1.2
  have hmem : ∀ p : ↥Y' × I, (p.2 : ℝ) * δ (y₀ p.1) ∈ Icc (0 : ℝ) 1 := fun p =>
    ⟨mul_nonneg p.2.2.1 (hδ0 _),
      (mul_le_of_le_one_left (hδ0 _) p.2.2.2).trans ((hδ1 _).trans (by norm_num))⟩
  let Ψ : C(↥Y' × I, Y × I) := ⟨fun p => (y₀ p.1, ⟨_, hmem p⟩),
    (y₀.continuous.comp continuous_fst).prodMk
      (((by fun_prop : Continuous fun p : ↥Y' × I => (p.2 : ℝ)).mul
        (hδc.comp (y₀.continuous.comp continuous_fst))).subtype_mk _)⟩
  have hΨD : ∀ p, k (Ψ p) ∉ D := fun p =>
    hoff _ _ (hy₀D p.1) (mul_le_of_le_one_left (hδ0 _) p.2.2.2)
  let k' : C(↥Y' × I, ↥Dᶜ) :=
    ⟨fun p => ⟨k (Ψ p), hΨD p⟩, (k.continuous.comp Ψ.continuous).subtype_mk _⟩
  let V : Set (Y × I) := (k ⁻¹' D)ᶜ
  let R : Set ↥V := {p | (p.1.2 : ℝ) ≤ δ p.1.1}
  have hR : IsClosed R := isClosed_le (by fun_prop) (hδc.comp (by fun_prop))
  have hR0 : ∀ p ∈ R, k (p.1.1, 0) ∉ D := fun p hp h => by
    have h0 : δ p.1.1 = 0 := by
      simp only [δ, infDist_zero_of_mem (show ((p.1.1, 0) : Y × I) ∈ A from Or.inl h), zero_div]
    have hp' : (p.1.2 : ℝ) ≤ δ p.1.1 := hp
    exact p.2 (show k p.1 ∈ D by
      rwa [show p.1 = (p.1.1, 0) from Prod.ext rfl (Subtype.ext
        (le_antisymm (hp'.trans h0.le) p.1.2.2.1))])
  have hinv : ∀ p : ↥R, (p.1.1.2 : ℝ) / δ p.1.1.1 ∈ Icc (0 : ℝ) 1 := fun p =>
    ⟨div_nonneg p.1.1.2.2.1 (hδ0 _), div_le_one_of_le₀ p.2 (hδ0 _)⟩
  have hbd : ∀ y : Y, k (y, 0) ∈ boundary n Q := fun y => by
    show c (ε y, 0) ∈ _
    rw [hc0]
    exact (ε y).2
  have hback : ∀ (y : Y) (h : k (y, 0) ∉ D), y₀ ⟨⟨_, h⟩, hbd y⟩ = y := fun y h => by
    simp [y₀, k, hc0]
  let h₁ : ↥Y' × I ≃ₜ ↥R :=
    { toFun := fun p => ⟨⟨Ψ p, hΨD p⟩, mul_le_of_le_one_left (hδ0 _) p.2.2.2⟩
      invFun := fun p => (⟨⟨k (p.1.1.1, 0), hR0 _ p.2⟩, hbd _⟩, ⟨_, hinv p⟩)
      left_inv := fun p => Prod.ext (Subtype.ext (Subtype.ext (hy₀ p.1))) (Subtype.ext
        (mul_div_cancel_right₀ _ (hδpos _ (hy₀D p.1)).ne'))
      right_inv := fun p => Subtype.ext (Subtype.ext (Prod.ext (hback _ _) (Subtype.ext (by
        show (p.1.1.2 : ℝ) / δ p.1.1.1 * δ (y₀ _) = _
        rw [hback, div_mul_cancel₀ _ (hδpos _ (hR0 _ p.2)).ne']))))
      continuous_toFun := (Ψ.continuous.subtype_mk _).subtype_mk _
      continuous_invFun := (((k.continuous.comp (by fun_prop :
          Continuous fun p : ↥R => ((p.1.1.1, 0) : Y × I))).subtype_mk _).subtype_mk _).prodMk
        (Continuous.subtype_mk ((by fun_prop : Continuous fun p : ↥R => (p.1.1.2 : ℝ)).div
          (hδc.comp (by fun_prop)) fun p => (hδpos _ (hR0 _ p.2)).ne') _) }
  have hkV : IsClosedEmbedding (Dᶜ.restrictPreimage k) := hk.restrictPreimage Dᶜ
  have hk' : IsClosedEmbedding k' :=
    hkV.comp (hR.isClosedEmbedding_subtypeVal.comp h₁.isClosedEmbedding)
  have hop' : IsOpen (k' '' {p | (p.2 : ℝ) < 1}) := by
    have hO : IsOpen (k '' ({p | (p.2 : ℝ) < 1} ∩ {p | (p.2 : ℝ) < δ p.1})) := by
      obtain ⟨O, hO, hOe⟩ := hk.isInducing.isOpen_iff.1
        ((isOpen_lt (by fun_prop : Continuous fun p : Y × I => (p.2 : ℝ))
          (continuous_const (y := (1 : ℝ)))).inter
          (isOpen_lt (by fun_prop : Continuous fun p : Y × I => (p.2 : ℝ))
            (hδc.comp continuous_fst)))
      convert hkop.inter hO using 1
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨⟨p, hp.1, rfl⟩, (Set.ext_iff.1 hOe p).2 hp⟩
      · rintro ⟨⟨p, -, rfl⟩, hp⟩
        exact ⟨p, (Set.ext_iff.1 hOe p).1 hp, rfl⟩
    convert hO.preimage (continuous_subtype_val : Continuous (Subtype.val : ↥Dᶜ → Q)) using 1
    ext ⟨x, hx⟩
    constructor
    · rintro ⟨p, hp : (p.2 : ℝ) < 1, hpe⟩
      refine ⟨Ψ p, ?_, congrArg Subtype.val hpe⟩
      have h : (p.2 : ℝ) * δ (y₀ p.1) < δ (y₀ p.1) :=
        mul_lt_of_lt_one_left (hδpos _ (hy₀D p.1)) hp
      exact ⟨h.trans_le ((hδ1 _).trans (by norm_num)), h⟩
    · rintro ⟨p, ⟨-, hp : (p.2 : ℝ) < δ p.1⟩, hpe : k p = x⟩
      subst hpe
      let q : ↥R := ⟨⟨p, hx⟩, hp.le⟩
      refine ⟨h₁.symm q, ?_, Subtype.ext (congrArg (fun r : ↥R => k r.1.1) (h₁.apply_symm_apply q))⟩
      exact (div_lt_one (hδpos _ (hR0 _ q.2))).2 hp
  -- the push
  let φ : C(I × I, I) := ⟨fun p => ⟨max (p.1 : ℝ) ((p.2 : ℝ) / 2), le_max_of_le_left p.1.2.1,
    max_le p.1.2.2 (by linarith [p.2.2.2])⟩, by fun_prop⟩
  obtain ⟨G, hGk, hGout⟩ := exists_collarPush_map hk' hop' φ
    fun s => Subtype.ext (max_eq_left (by linarith [s.2.2, show ((1 : I) : ℝ) = 1 from rfl]))
  have hbk : ∀ q τ, (k' (q, τ) : Q) ∈ boundary n Q → (τ : ℝ) = 0 := fun q τ h => by
    have h' : (τ : ℝ) * δ (y₀ q) = 0 := congrArg Subtype.val (hcb _ _ h)
    exact (mul_eq_zero.1 h').resolve_right (hδpos _ (hy₀D q)).ne'
  have hk'0 : ∀ q, k' (q, 0) = q.1 := fun q => Subtype.ext (by
    rw [← hy₀ q]
    exact congrArg k (Prod.ext rfl (Subtype.ext (zero_mul _))))
  have hbr : ∀ x : ↥Dᶜ, (x : Q) ∈ boundary n Q → x ∈ range k' := fun x hx =>
    ⟨(⟨x, hx⟩, 0), hk'0 _⟩
  have hG0 : ∀ x, G (x, 0) = x := fun x => by
    by_cases hx : x ∈ range k'
    · obtain ⟨⟨q, τ⟩, rfl⟩ := hx
      rw [hGk]
      exact congrArg (fun r => k' (q, r)) (Subtype.ext (by simp [φ, τ.2.1]))
    · exact hGout x hx 0
  have hG1 : ∀ x, (G (x, 1) : Q) ∉ boundary n Q := fun x h => by
    by_cases hx : x ∈ range k'
    · obtain ⟨⟨q, τ⟩, rfl⟩ := hx
      rw [hGk] at h
      have h' : max (τ : ℝ) (1 / 2) = 0 := hbk _ _ h
      linarith [le_max_right (τ : ℝ) (1 / 2)]
    · rw [hGout x hx 1] at h
      exact hx (hbr x h)
  refine ⟨G, hG0, hG1, fun x s h => ?_⟩
  by_cases hx : x ∈ range k'
  · obtain ⟨⟨q, τ⟩, rfl⟩ := hx
    rw [hGk] at h
    have h' : max (τ : ℝ) ((s : ℝ) / 2) = 0 := hbk _ _ h
    rw [hGk]
    refine congrArg (fun r => k' (q, r)) (Subtype.ext ?_)
    show max (τ : ℝ) ((s : ℝ) / 2) = (τ : ℝ)
    exact h'.trans (le_antisymm τ.2.1 ((le_max_left _ _).trans h'.le))
  · exact hGout x hx s

/-- **The complement deforms into the interior.** -/
theorem exists_homotopyEquiv_interior_compl (hQ : IsTopologicalManifold n Q) {e : C(Y, Q)}
    (he : IsEmbedding e) (heb : range e = boundary n Q) (hD : IsClosed D) :
    ∃ h : ContinuousMap.HomotopyEquiv ↥((Subtype.val ⁻¹' D : Set ↥(boundary n Q)ᶜ)ᶜ) ↥Dᶜ,
      h.toFun = interiorComplIncl n D := by
  obtain ⟨G, hG0, hG1, hGb⟩ := exists_push_interior_compl hQ he heb hD
  have hG : ∀ x : ↥Dᶜ, (x : Q) ∉ boundary n Q → ∀ s, (G (x, s) : Q) ∉ boundary n Q :=
    fun x hb s h => hb (by rwa [hGb x s h] at h)
  let j := interiorComplIncl n D
  let g : C(↥Dᶜ, ↥((Subtype.val ⁻¹' D : Set ↥(boundary n Q)ᶜ)ᶜ)) :=
    ⟨fun x => ⟨⟨(G (x, 1) : Q), hG1 x⟩, (G (x, 1)).2⟩,
      ((continuous_subtype_val.comp (G.continuous.comp (by fun_prop))).subtype_mk _).subtype_mk _⟩
  let Hi : C(I × ↥((Subtype.val ⁻¹' D : Set ↥(boundary n Q)ᶜ)ᶜ),
      ↥((Subtype.val ⁻¹' D : Set ↥(boundary n Q)ᶜ)ᶜ)) :=
    ⟨fun p => ⟨⟨(G (j p.2, p.1) : Q), hG (j p.2) p.2.1.2 p.1⟩, (G (j p.2, p.1)).2⟩,
      ((continuous_subtype_val.comp (G.continuous.comp ((j.continuous.comp continuous_snd).prodMk
        continuous_fst))).subtype_mk _).subtype_mk _⟩
  have h₁' : (ContinuousMap.id _).Homotopic (g.comp j) :=
    ⟨{ toContinuousMap := Hi
       map_zero_left := fun x => Subtype.ext (Subtype.ext (congrArg (fun z : ↥Dᶜ => (z : Q)) (hG0
           (j x))))
       map_one_left := fun x => rfl }⟩
  have h₂' : (ContinuousMap.id _).Homotopic (j.comp g) :=
    ⟨{ toFun := fun p => G (p.2, p.1)
       continuous_toFun := G.continuous.comp (by fun_prop)
       map_zero_left := hG0
       map_one_left := fun x => rfl }⟩
  exact ⟨⟨j, g, h₁'.symm, h₂'.symm⟩, rfl⟩

end FarTopology.CG
