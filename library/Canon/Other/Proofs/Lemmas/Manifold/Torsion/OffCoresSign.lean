import Canon.Other.Proofs.Lemmas.Manifold.Torsion.AuxiliarySign
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoreClass
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.MaximalAbelianExists
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SignRoute.TorsionLimit

/-!
# The sign of the torsion off the cores and an auxiliary circle

The faces of a closed triangulated manifold off some circles are weighted by one cocycle for each
circle, the last circle linking each of the `n` others once. When at generic points their twisted
torsion is a sign times a monomial times a function that behaves on the line of the last variable
like `(t - t⁻¹) ^ (n - 1)`, the sign times that of the sign-refined real torsion is
`(-1) ^ (n + 1)`. The bases of the homology are arcs, the cycle weighted once, and the cycle.

## Main definitions

* `Canon.BasedChainComplex.weightTwist`

## Main results

* `Canon.BasedChainComplex.sign_mul_eq_of_linking_one`
-/

noncomputable section

open Complex Filter Topology Finset Module Matrix

namespace Canon.BasedChainComplex

variable {σ : Type*} [Fintype σ] {deg : σ → ℕ} {d : σ → σ → ℤ} {off : σ → Prop} [DecidablePred off]

/-- The real incidence numbers of the faces off a subcomplex square to zero. -/
theorem IsSquareZero.off_real (hd : IsSquareZero deg d) (hup : ∀ r s, off r → d r s ≠ 0 → off s) :
    IsSquareZero (fun s : Subtype off => deg s) fun r s => (d r s : ℝ) :=
  (hd.restrict fun r t _ hr _ hrt _ => hup r t hr hrt).map (Int.castRingHom ℝ)

/-- The incidence numbers twisted by the exponential of twice a combination of the weights. -/
def weightTwist {J : Type*} [Fintype J] (d : σ → σ → ℤ) (g : J → σ → σ → ℝ) (u : J → ℂ)
    (r s : σ) : ℂ :=
  (d r s : ℂ) * exp (2 * ∑ i, u i * (g i r s : ℂ))

/-- Twisted by weights that are additive on the chains of faces off a subcomplex, the faces off
it still square to zero. -/
theorem IsSquareZero.off_weightTwist {J : Type*} [Fintype J] (hd : IsSquareZero deg d)
    (hup : ∀ r s, off r → d r s ≠ 0 → off s) {g : J → σ → σ → ℝ}
    (hg : ∀ i r t t' s, off r → d r t ≠ 0 → d t s ≠ 0 → d r t' ≠ 0 → d t' s ≠ 0 →
      g i r t + g i t s = g i r t' + g i t' s) (u : J → ℂ) :
    IsSquareZero (fun s : Subtype off => deg s) fun r s => weightTwist d g u r s := by
  refine (hd.restrict (p := off) fun r t _ hr _ hrt _ => hup r t hr hrt).twist (R := ℂ)
    (w := fun r s : Subtype off => Units.mk0 (exp (2 * ∑ i, u i * (g i r s : ℂ))) (exp_ne_zero _))
    fun r t t' s h₁ h₂ h₃ h₄ => Units.ext ?_
  simp only [Units.val_mul, Units.val_mk0, ← exp_add, ← mul_add, ← sum_add_distrib]
  refine congrArg _ (congrArg _ (sum_congr rfl fun i _ => ?_))
  rw [← ofReal_add, ← ofReal_add, hg i r t t' s r.2 h₁ h₂ h₃ h₄]

set_option maxHeartbeats 1000000 in
open Classical in
/-- Let the last of `n + 1` circles link the others once: for each other circle `b` a combination
of the weight of a circle `a` with the last one extends over `b` with winding one for `a = b`
and zero otherwise, and the cycle weighted last has coefficient minus one along `b`. Then the
sign of the generic torsion times that of the sign-refined real one is `(-1) ^ (n + 1)`. -/
theorem sign_mul_eq_of_linking_one (hd : IsSquareZero deg d)
    (hdeg : ∀ r s, d r s ≠ 0 → deg s = deg r + 1) (hdeg₃ : ∀ s, deg s ≤ 3)
    (hup : ∀ r s, off r → d r s ≠ 0 → off s) {n : ℕ} (hn : n ≠ 0)
    (g : Fin (n + 1) → σ → σ → ℝ)
    (hg : ∀ i r t t' s, off r → d r t ≠ 0 → d t s ≠ 0 → d r t' ≠ 0 → d t' s ≠ 0 →
      g i r t + g i t s = g i r t' + g i t' s)
    (μ : σ → ℝ) (hμ : ∀ s, μ s ≠ 0 → deg s = 3) (hcyc : ∀ r, ∑ s, (d r s : ℝ) * μ s = 0)
    (V : Fin n → Finset σ) (hV : ∀ b, ∀ x ∈ V b, deg x = 0)
    (hA : ∀ b t, deg t = 1 → ¬off t → ∑ x ∈ V b, d x t = 0)
    (hext : ∀ a b : Fin n, ∃ (k : ℝ) (u : σ → σ → ℝ) (φ : σ → ℝ) (e : σ → ℝ),
      (∀ t, off t → e t = 0) ∧
      (∀ x t t' s, x ∈ V b → d x t ≠ 0 → d t s ≠ 0 → d x t' ≠ 0 → d t' s ≠ 0 →
        u x t + u t s = u x t' + u t' s) ∧
      (∀ x t s, x ∈ V b → d x t ≠ 0 → off t → d t s ≠ 0 →
        g a.castSucc t s + k * g (Fin.last n) t s = u t s + (φ s - φ t)) ∧
      (∀ t, deg t = 1 → (∃ x ∈ V b, d x t ≠ 0) →
        weightedChain d 1 (weightedChain d (g (Fin.last n)) μ) t = -1 * e t) ∧
      ∑ x ∈ V b, ∑ t with deg t = 1, weighted d u x t * e t = if a = b then 1 else 0)
    (hb : (offComplex (hd.off_real hup)).HomologyBasis) (arc : Fin n → σ → ℝ)
    (harc : ∀ a, ∀ r, off r → deg r = 0 → weightedChain d 1 (arc a) r = 0)
    (hone : ∀ a b, coreSum deg d (V b) (arc a) = if a = b then 1 else 0)
    (z : ∀ i, Fin ((offComplex (hd.off_real hup)).betti i) →
      (offComplex (hd.off_real hup)).cycles i)
    (hz : ∀ i j, (offComplex (hd.off_real hup)).homologyMk i (z i j) = hb i j)
    (b₀ : (offComplex (hd.off_real hup)).betti 0 = 0)
    (b₁ : (offComplex (hd.off_real hup)).betti 1 = n)
    (b₂ : (offComplex (hd.off_real hup)).betti 2 = n + 1)
    (b₃ : (offComplex (hd.off_real hup)).betti 3 = 1)
    (z₁ : ∀ j, (z 1 j).1 = offChain _ 1 (arc (j.cast b₁)))
    (z₂ : ∀ j, (z 2 j).1 = offChain _ 2 (weightedChain d (g (j.cast b₂)) μ))
    (z₃ : ∀ j, (z 3 j).1 = offChain _ 3 μ)
    {f : (Fin (n + 1) → ℂ) → ℂ} (hf : Continuous f) {ε : ℤˣ} {v : Fin (n + 1) → ℤ}
    (hgen : ∀ u, (∀ i, exp (2 * u i) ≠ 1) →
      ∀ h : (ofFaces (fun s : Subtype off => deg s) _ (hd.off_weightTwist hup hg u)).IsAcyclic,
        h.torsion = ((ε : ℤ) : ℂ) * exp (∑ i, (v i : ℂ) * u i) * f u)
    {gf : ℂ → ℂ} (hgf : Continuous gf) (hgf₀ : gf 0 = 1)
    (hline : ∀ u, f (Pi.single (Fin.last n) u) = (exp u - exp (-u)) ^ (n - 1) * gf u) :
    (SignType.sign ((offComplex (hd.off_real hup)).signRefinedTorsion hb) : ℤ) * (ε : ℤ) =
      (-1) ^ (n + 1) := by
  have hR : IsSquareZero (fun s : Subtype off => deg s) fun r s => (d r s : ℝ) := hd.off_real hup
  let Acy : (Fin (n + 1) → ℂ) → Prop := fun u =>
    (ofFaces (fun s : Subtype off => deg s) _ (hd.off_weightTwist hup hg u)).IsAcyclic
  let T : (Fin (n + 1) → ℂ) → ℂ := fun u => if h : Acy u then IsAcyclic.torsion h else 0
  have hfam : ∀ u₀, Acy u₀ → (∀ᶠ u in 𝓝 u₀, Acy u) ∧ ContinuousAt T u₀ := fun u₀ h₀ => by
    obtain ⟨hev, G, hG, hTG⟩ := eventually_isAcyclic_and_tendsto_torsion u₀
      (fun u (r s : Subtype off) => weightTwist d g u r s)
      (fun r s => (continuous_const.mul (continuous_exp.comp (continuous_const.mul
        (continuous_finsetSum _ fun i _ => (continuous_apply i).mul
          continuous_const)))).continuousAt)
      (fun u => hd.off_weightTwist hup hg u) h₀
    refine ⟨hev, hG.congr ?_⟩
    filter_upwards [hev, hTG] with u hu hGu
    exact ((dif_pos hu).trans (hGu hu)).symm
  -- the cycles weighted once and twice
  have hS : ∀ i r, off r → deg r = 1 →
      weightedChain d 1 (weightedChain d (g i) μ) r = 0 := fun i r hr h1 =>
    weightedChain_one_weightedChain hdeg hup hd (hg i) (i := 1)
      (fun r _ _ => (weightedChain_one μ r).trans (hcyc r)) hr h1
  have hz₁ : ∀ a r, off r → deg r = 0 →
      weightedChain d 1 (weightedChain d (g (Fin.last n)) (weightedChain d (g a) μ)) r = 0 :=
    fun a r hr h0 => weightedChain_one_weightedChain hdeg hup hd (hg _) (i := 0) (hS a) hr h0
  have hsum : ∀ a b : Fin n, coreSum deg d (V b)
      (weightedChain d (g (Fin.last n)) (weightedChain d (g a.castSucc) μ)) =
        if a = b then (-1 : ℝ) else 0 := fun a b => by
    obtain ⟨k, u, φ, e, he, hu, hx, hcore, hW⟩ := hext a b
    have := mul_coreSum_weightedChain hd hdeg (hV b) (hA b) (hg a.castSucc) (hg (Fin.last n)) hu
      μ hμ hcyc e he 1 k (-1) (if a = b then 1 else 0) φ
      (fun x t s h₁ h₂ h₃ h₄ => by rw [one_mul]; exact hx x t s h₁ h₂ h₃ h₄) hcore hW
    rw [one_mul] at this
    rw [this]
    split_ifs <;> ring
  -- the real torsion near one on the last line
  have hexp : ∀ x, IsSquareZero (fun s : Subtype off => deg s)
      (expTwist (fun r s : Subtype off => d r s) (fun r s => g (Fin.last n) r s) Real.exp x) :=
    fun x => (hd.restrict (p := off) fun r t _ hr _ hrt _ => hup r t hr hrt).twist (R := ℝ)
      (w := fun r s : Subtype off => Units.mk0 (Real.exp (x * g (Fin.last n) r s))
        (Real.exp_ne_zero _))
      fun r t t' s h₁ h₂ h₃ h₄ => Units.ext (by
        simp only [Units.val_mul, Units.val_mk0, ← Real.exp_add, ← mul_add]
        rw [hg _ r t t' s r.2 h₁ h₂ h₃ h₄])
  have hmap : ∀ i (w : σ → ℝ), weightedMap (fun s : Subtype off => deg s)
      (fun r s : Subtype off => d r s) hR (fun r s => g (Fin.last n) r s) i
        (offChain hR (i + 1) w) = offChain hR i (weightedChain d (g (Fin.last n)) w) :=
    fun i w => weighted_mulVec_offChain hR hdeg hup (g (Fin.last n)) i w
  have hlim := eventually_torsion_mul_neg_prod_pos (deg := fun s : Subtype off => deg s)
    (d := fun r s : Subtype off => d r s) (fun s => hdeg₃ s) hR (fun r s => g (Fin.last n) r s)
    hexp hb (fun a => z 1 (a.cast b₁.symm)) (fun a => z 2 (a.cast b₂.symm))
    (z 3 ((0 : Fin 1).cast b₃.symm)) b₀ b₁ b₂ b₃ (fun j => by simpa using hz 1 j)
    (fun j => by simpa using hz 2 j)
    (fun j => by
      rw [hz 3]
      exact congrArg (hb 3) (Fin.ext (by
        have hj : (j : ℕ) < 1 := j.isLt.trans_eq b₃
        simp only [Fin.val_cast, Fin.val_zero]
        omega)))
    (fun _ => -1) (fun _ => neg_ne_zero.2 one_ne_zero)
    (by
      rw [z₃, hmap, z₂]
      simp only [Fin.cast_cast, Fin.cast_eq_self, sub_self]
      exact Submodule.zero_mem _)
    fun a => by
      rw [z₂, hmap, z₁]
      simp only [Fin.cast_cast, Fin.cast_eq_self]
      exact offChain_sub_smul_mem_boundaries hR hdeg hup hd V hV hA
        ((hb 1).reindex (finCongr b₁)) arc harc (fun b => by
          rw [Basis.reindex_apply, ← hz]
          exact congrArg _ (Subtype.ext ((z₁ _).trans (by simp)).symm))
        hone _ (hz₁ a.castSucc) a (-1) (hsum a)
  refine sign_mul_eq_of_generic (T := T) (Acy := Acy) (v := v) hn hf (fun u h => (hfam u h).1)
    (fun u h => (hfam u h).2) (fun u hu h => by simp only [T, dif_pos h]; exact hgen u hu h)
    ?_ hgf hgf₀ hline
  filter_upwards [hlim] with x ⟨h, hpos⟩
  have key : ∀ (a : Subtype off → Subtype off → ℂ) (ha : IsSquareZero (fun s : Subtype off =>
      deg s) a), a = (fun r s => ((expTwist (fun r s : Subtype off => d r s)
        (fun r s => g (Fin.last n) r s) Real.exp x r s : ℝ) : ℂ)) →
      ∃ h' : (ofFaces _ a ha).IsAcyclic, h'.torsion = (h.torsion : ℂ) := by
    rintro a ha rfl
    obtain ⟨hiff, heq⟩ := isAcyclic_baseChange_field
      (ofFaces (fun s : Subtype off => deg s) _ (hexp x)) Complex.ofRealHom
    exact ⟨hiff.1 h, heq h (hiff.1 h)⟩
  obtain ⟨h', ht⟩ := key _ (hd.off_weightTwist hup hg (Pi.single (Fin.last n) ((x / 2 : ℝ) : ℂ)))
    (funext₂ fun r s => by
      rw [weightTwist, expTwist, Finset.sum_eq_single (Fin.last n) (fun i _ hi => by
        rw [Pi.single_eq_of_ne hi, zero_mul]) (fun h => absurd (mem_univ _) h), Pi.single_eq_same]
      push_cast
      ring_nf)
  refine ⟨h', h.torsion, by simp only [T, dif_pos (show Acy _ from h')]; exact ht, ?_⟩
  simpa [Finset.prod_const] using hpos

end Canon.BasedChainComplex

end
