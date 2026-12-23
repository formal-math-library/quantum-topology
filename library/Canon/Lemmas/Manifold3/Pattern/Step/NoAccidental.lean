/-
Cusp elements of an edge group are shown by the pattern of the edge.
-/
import Canon.Lemmas.Manifold3.Pattern.Step.Cuspidal

/-!
# No accidental parabolics

In the reflection group of a piece let `U` be a set of faces preserved by a subgroup `Q` of the
group of the piece, so that the extension of the reflections in `U` by `Q` is the group of an edge
of a tree of pieces.  If no nontrivial element of `Q` fixes a face in `U` and no ideal vertex has
its four faces in `U`, an element of infinite order of that group with a power in a free abelian
subgroup of rank two is, up to powers and conjugation there, an element of `Q` of a cusp or the
product of the reflections in the two sides of a cusp in `U`.

## Main results

* `Manifold3.Pattern.TreeOfPieces.exists_conj_pow_eq_of_cusps`: the cusp elements of the subgroup.
* `Manifold3.Pattern.TreeOfPieces.noAccidental_of_cusps`: the condition on accidental parabolics.
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

open Function SemidirectProduct

noncomputable section

namespace Manifold3.Pattern.TreeOfPieces

open CoxeterExtension

section Child

variable {P F : Type} [Group P] [MulAction P F] {C : SimpleGraph F} {hC : IsInvariant P C}

/-- An element supported in an invariant set that is conjugate to another one is conjugate within
the set to the retraction of that one. -/
theorem eq_conj_coxeterRetraction {U : Set F} {z y : Ext hC} {a : C.coxeterMatrix.Group}
    (hz : C.coxeterRetraction U z.left = z.left) (hU : (y.right • ·) ⁻¹' U = U)
    (h : z = inl a * y * (inl a)⁻¹) :
    z = inl (C.coxeterRetraction U a) * ⟨C.coxeterRetraction U y.left, y.right⟩ *
      (inl (C.coxeterRetraction U a))⁻¹ := by
  have hl := congrArg SemidirectProduct.left h
  have hr := congrArg SemidirectProduct.right h
  simp only [mul_left, mul_right, inv_left, inv_right, left_inl, right_inl, map_one,
    MulAut.one_apply, inv_one, mul_one, one_mul] at hl hr
  refine SemidirectProduct.ext ?_ ?_
  · simp only [mul_left, mul_right, inv_left, left_inl, right_inl, map_one, MulAut.one_apply,
      inv_one, one_mul]
    rw [← hz, hl, map_mul, map_mul, C.coxeterRetraction_autHom, hU, map_inv]
  · simp [hr]

/-- **Cusp elements of the group of an edge in the child.** -/
theorem exists_conj_pow_eq_of_cusps (hS : IsSurfacePattern P C)
    (htf : ∀ (g : P) (k : ℕ), k ≠ 0 → g ^ k = 1 → g = 1)
    (hfree : ∀ f : Multiplicative (ℤ × ℤ) →* P, Injective f → ∀ q (u : F), f q • u = u → q = 1)
    (hfix : ∀ g : P, g ≠ 1 → ∀ u v w : F, g • u = u → g • v = v → g • w = w →
      u = v ∨ u = w ∨ v = w)
    (Q : Subgroup P) {U : Set F} (hU : ∀ g ∈ Q, (g • ·) ⁻¹' U = U)
    (hcross : ∀ g ∈ Q, g ≠ 1 → ∀ u ∈ U, g • u ≠ u)
    (hsquare : ∀ a b c d, IsSquare C a b c d → a ∈ U → b ∈ U → c ∈ U → d ∈ U → False)
    {w : Ext hC} (hw : w.right ∈ Q) (hwU : C.coxeterRetraction U w.left = w.left)
    (hinf : ¬IsOfFinOrder w) {f : Multiplicative (ℤ × ℤ) →* Ext hC} (hf : Injective f) {n : ℕ}
    (hn : n ≠ 0) (hmem : w ^ n ∈ f.range) :
    ∃ (c : C.coxeterMatrix.Group) (m : ℕ), C.coxeterRetraction U c = c ∧ m ≠ 0 ∧
      ((∃ g ∈ Q, g ≠ 1 ∧ inl c * w ^ m * (inl c)⁻¹ = incl hC g ∧
          ((∃ φ : Multiplicative (ℤ × ℤ) →* P, Injective φ ∧ g ∈ φ.range) ∨
            ∃ u v : F, u ≠ v ∧ ¬C.Adj u v ∧ g • u = u ∧ g • v = v)) ∨
        ∃ (p : ℤ) (u v : F), p ≠ 0 ∧ u ∈ U ∧ v ∈ U ∧ HasCuspPair P C u v ∧
          inl c * w ^ m * (inl c)⁻¹ = (gen hC u * gen hC v) ^ p) := by
  classical
  obtain ⟨q, hq⟩ := hmem
  have hne : ∀ m : ℕ, m ≠ 0 → w ^ m ≠ 1 := fun m hm e =>
    hinf (isOfFinOrder_iff_pow_eq_one.2 ⟨m, Nat.pos_of_ne_zero hm, e⟩)
  have hrQ : ∀ m : ℕ, (w ^ m).right ∈ Q := fun m => by
    rw [SimpleGraph.ext_right_pow]
    exact pow_mem hw m
  have hlU : ∀ m : ℕ, C.coxeterRetraction U (w ^ m).left = (w ^ m).left :=
    C.coxeterRetraction_left_pow hC hwU fun u hu => by
      have := (hU _ hw).ge hu
      exact this
  have hRR : ∀ y : C.coxeterMatrix.Group,
      C.coxeterRetraction U (C.coxeterRetraction U y) = C.coxeterRetraction U y := fun y => by
    rw [SimpleGraph.coxeterRetraction_coxeterRetraction, Set.inter_self]
  rcases exists_conj_inr_or_exists_cuspPair hC hS hfree hfix hf with
    ⟨a, ha⟩ | ⟨a, e, u, v, ⟨r, hr⟩, he, huv, heuv⟩
  · have hφ : Injective (rightHom.comp f : Multiplicative (ℤ × ℤ) →* P) :=
      (injective_iff_map_eq_one _).2 fun s hs => (injective_iff_map_eq_one f).1 hf s (by
        rw [ha s, show (f s).right = 1 from hs, map_one, mul_one, mul_inv_cancel])
    have hg : (w ^ n).right = (rightHom.comp f) q := (congrArg SemidirectProduct.right hq).symm
    have h' := eq_conj_coxeterRetraction (y := inr (f q).right) (hlU n)
      (by rw [right_inr]; exact hU _ (by rw [hq]; exact hrQ n)) (hq.symm.trans (ha q))
    rw [left_inr, map_one, right_inr] at h'
    refine ⟨(C.coxeterRetraction U a)⁻¹, n, by rw [map_inv, hRR], hn,
      Or.inl ⟨_, hrQ n, fun e1 => hne n hn ?_, ?_, Or.inl ⟨_, hφ, q, hg.symm⟩⟩⟩
    · rw [← hq, show q = 1 from hφ (by rw [← hg, e1, map_one]), map_one]
    · conv_lhs => rw [h', map_inv, inv_inv]
      simp only [← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right]
      exact SemidirectProduct.ext (by simp [incl]) (by simp [hg])
  -- the element commutes with one written in the two sides of a cusp
  set z := (inl a)⁻¹ * w ^ n * inl a with hz
  have hze : Commute z (inl e) := by
    have hc : Commute (f q) (inl a * inl e * (inl a)⁻¹) := hr ▸ (Commute.all q r).map f
    have := hc.map (MulAut.conj (inl a : Ext hC)⁻¹).toMonoidHom
    simpa [MulAut.conj_apply, hz, hq, mul_assoc] using this
  have hswap : z.right * z.right ∈ MulAction.stabilizer P u ⊓ MulAction.stabilizer P v := by
    have h' := congrArg SemidirectProduct.left hze.eq
    simp only [mul_left, left_inl, right_inl, map_one, MulAut.one_apply] at h'
    have hsupp := C.coxeterRetraction_image_autHom hC z.right heuv
    rw [show autHom hC z.right e = z.left⁻¹ * e * z.left by
      rw [mul_assoc, ← h', inv_mul_cancel_left]] at hsupp
    obtain ⟨hu, hv⟩ := SimpleGraph.pair_subset_of_conj heuv he hsupp
    rw [Set.image_pair] at hu hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    refine Subgroup.mem_inf.2 ⟨?_, ?_⟩ <;> rw [MulAction.mem_stabilizer_iff, mul_smul]
    all_goals
      rcases hu with hu | hu <;> rcases hv with hv | hv
      all_goals first
        | exact absurd (hu.trans hv.symm) huv.1
        | simp only [← hu, ← hv]
  set g := z.right * z.right with hg
  have hgu : g • u = u := (Subgroup.mem_inf.1 hswap).1
  have hgv : g • v = v := (Subgroup.mem_inf.1 hswap).2
  have hde : Commute (z * z).left e := by
    have h' := congrArg SemidirectProduct.left (hze.mul_left hze).eq
    rw [mul_left (z * z) (inl e), mul_left (inl e) (z * z), left_inl, right_inl, map_one,
      MulAut.one_apply, mul_right, ← hg, SimpleGraph.autHom_eq_self_of_fixed (p := g) (by
        rintro y (rfl | rfl)
        exacts [hgu, hgv]) heuv] at h'
    exact h'
  have hd := SimpleGraph.coxeterRetraction_eq_self_of_commute heuv he hde
  have hwz : w ^ (2 * n) = inl a * (z * z) * (inl a)⁻¹ := by
    rw [two_mul, pow_add, hz]; group
  have hzr : (z * z).right = g := mul_right z z
  have hgQ : g ∈ Q := by
    have := hrQ (2 * n)
    rw [hwz] at this
    simpa [hg] using this
  have hw2 := eq_conj_coxeterRetraction (y := z * z) (hlU (2 * n))
    (by rw [hzr]; exact hU g hgQ) hwz
  set c := C.coxeterRetraction U a with hc
  set d := C.coxeterRetraction U (z * z).left with hd'
  rw [hzr] at hw2
  have hcU : C.coxeterRetraction U c⁻¹ = c⁻¹ := by rw [map_inv, hc, hRR]
  have hL : (C.neighborSet u ∩ C.neighborSet v).Finite := finite_common_neighbours hS huv.1 huv.2.1
  by_cases hg1 : g = 1
  swap
  · -- a translation of a strip
    have hdU : d = 1 := by
      rw [hd', ← hd, SimpleGraph.coxeterRetraction_coxeterRetraction]
      refine (congrArg (fun s => C.coxeterRetraction s (z * z).left)
        (Set.eq_empty_iff_forall_notMem.2 fun l hl => ?_)).trans (C.coxeterRetraction_empty _)
      obtain ⟨hlU', (rfl | rfl) | hl⟩ := hl
      · exact hcross g hgQ hg1 _ hlU' hgu
      · exact hcross g hgQ hg1 _ hlU' hgv
      have himg : hL.toFinset.image (g • ·) = hL.toFinset := by
        refine Finset.eq_of_subset_of_card_le (fun m hm => ?_) ?_
        · obtain ⟨m, hm', rfl⟩ := Finset.mem_image.1 hm
          rw [Set.Finite.mem_toFinset] at hm' ⊢
          refine ⟨?_, ?_⟩
          · simpa [hgu] using hC g hm'.1
          · simpa [hgv] using hC g hm'.2
        · rw [Finset.card_image_of_injective _ (MulAction.injective g)]
      obtain ⟨m, hm, hml⟩ := SimpleGraph.exists_pow_smul_eq_of_image_eq (MulAction.injective g)
        himg (hL.mem_toFinset.2 hl)
      exact hcross (g ^ m) (pow_mem hgQ m) (fun e1 => hg1 (htf g m hm.ne' e1)) l hlU' hml
    refine ⟨c⁻¹, 2 * n, hcU, by omega, Or.inl ⟨g, hgQ, hg1, ?_,
      Or.inr ⟨u, v, huv.1, huv.2.1, hgu, hgv⟩⟩⟩
    rw [hw2, map_inv, inv_inv, hdU]
    simp only [← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right]
    exact SemidirectProduct.ext (by simp [incl]) (by simp)
  -- a product of reflections
  replace hw2 : w ^ (2 * n) = inl c * inl d * (inl c)⁻¹ := by
    rw [hw2]
    congr 2
    exact SemidirectProduct.ext (by simp) (by simp [hg1])
  have hdinf : ¬IsOfFinOrder d := fun hfin => by
    obtain ⟨k, hk, hk1⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
    refine hne (2 * n * k) (Nat.mul_ne_zero (by omega) hk.ne') ?_
    rw [pow_mul, hw2, conj_pow, ← map_pow, hk1, map_one, mul_one, mul_inv_cancel]
  set S := U ∩ ({u, v} ∪ C.neighborSet u ∩ C.neighborSet v) with hSdef
  have hdS : C.coxeterRetraction S d = d := by
    have hd0 : d = C.coxeterRetraction S (z * z).left := by
      conv_lhs => rw [hd', ← hd, SimpleGraph.coxeterRetraction_coxeterRetraction]
    rw [hd0, SimpleGraph.coxeterRetraction_coxeterRetraction, Set.inter_self]
  suffices ∃ (p r : F) (c : C.coxeterMatrix.Group) (m : ℕ) (j : ℤ), p ∈ U ∧ r ∈ U ∧
      HasCuspPair P C p r ∧ C.coxeterRetraction U c = c ∧ m ≠ 0 ∧ j ≠ 0 ∧
      inl c * w ^ m * (inl c)⁻¹ = (gen hC p * gen hC r) ^ j by
    obtain ⟨p, r, c, m, j, hp, hr, hpr, hc, hm, hj, h⟩ := this
    exact ⟨c, m, hc, hm, Or.inr ⟨j, p, r, hj, hp, hr, hpr, h⟩⟩
  -- a pair of sides in the set, with the others adjacent to both
  have hpair : ∀ p r : F, p ∈ U → r ∈ U → HasCuspPair P C p r → ∀ C₀ : Set F, C.IsClique C₀ →
      (∀ l ∈ C₀, C.Adj l p) → (∀ l ∈ C₀, C.Adj l r) → S ⊆ {p, r} ∪ C₀ →
      ∃ (p r : F) (c : C.coxeterMatrix.Group) (m : ℕ) (j : ℤ), p ∈ U ∧ r ∈ U ∧
        HasCuspPair P C p r ∧ C.coxeterRetraction U c = c ∧ m ≠ 0 ∧ j ≠ 0 ∧
        inl c * w ^ m * (inl c)⁻¹ = (gen hC p * gen hC r) ^ j := by
    intro p r hp hr hpr C₀ hC₀ hap har hsub
    have hsq := SimpleGraph.mul_self_eq_of_subset_pair_union hC₀ hap har
      (SimpleGraph.coxeterRetraction_eq_self_of_subset hsub hdS)
    obtain ⟨j, hj⟩ := SimpleGraph.exists_sq_eq_zpow_of_pair (u := p) (v := r)
      (y := C.coxeterRetraction {p, r} d)
      (by rw [SimpleGraph.coxeterRetraction_coxeterRetraction, Set.inter_self])
    rw [hj] at hsq
    have hgen : gen hC p * gen hC r = inl (C.coxeterMatrix.toCoxeterSystem.simple p *
        C.coxeterMatrix.toCoxeterSystem.simple r) := (map_mul _ _ _).symm
    refine ⟨p, r, c⁻¹, 4 * n, j, hp, hr, hpr, hcU, by omega, fun hj0 => hdinf ?_, ?_⟩
    · exact isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by rw [pow_two, hsq, hj0, zpow_zero]⟩
    · rw [hgen, ← map_zpow, ← hsq, show 4 * n = 2 * n + 2 * n by omega, pow_add, hw2, map_mul,
        map_inv, inv_inv]
      group
  obtain ⟨p, hp, r, hrS, hpr, hpr'⟩ := SimpleGraph.exists_pair_of_not_isOfFinOrder hdS hdinf
  by_cases hbd : ∃ b b', b ≠ b' ∧ ¬C.Adj b b' ∧ b ∈ C.neighborSet u ∩ C.neighborSet v ∧
      b' ∈ C.neighborSet u ∩ C.neighborSet v
  · obtain ⟨b, b', hbb, hbb', hb, hb'⟩ := hbd
    have hsq : IsSquare C u b v b' :=
      ⟨hb.1, hb.2.symm, hb'.2, hb'.1.symm, huv.1, hbb, huv.2.1, hbb'⟩
    have hcorner := hS.eq_or_eq_of_adj u b v b' hsq
    have hb2 : HasCuspPair P C b b' := ⟨hbb, hbb', Or.inr
      ⟨u, v, huv.1, huv.2.1, hb.1.symm, hb.2.symm, hb'.1.symm, hb'.2.symm⟩⟩
    by_cases huvU : u ∈ U ∧ v ∈ U
    · refine hpair u v huvU.1 huvU.2 huv ({b, b'} ∩ U) ?_ ?_ ?_ ?_
      · rintro l ⟨rfl | rfl, hl⟩ l' ⟨rfl | rfl, hl'⟩ hll
        exacts [absurd rfl hll, (hsquare _ _ _ _ hsq huvU.1 hl huvU.2 hl').elim,
          (hsquare _ _ _ _ hsq huvU.1 hl' huvU.2 hl).elim, absurd rfl hll]
      · rintro l ⟨rfl | rfl, -⟩
        exacts [hb.1.symm, hb'.1.symm]
      · rintro l ⟨rfl | rfl, -⟩
        exacts [hb.2.symm, hb'.2.symm]
      · rintro l ⟨hlU', hl | hl⟩
        · exact Or.inl hl
        · exact Or.inr ⟨hcorner l hl.1 hl.2, hlU'⟩
    · have hclique : C.IsClique (({u, v} : Set F) ∩ U) := by
        rintro l ⟨rfl | rfl, hl⟩ l' ⟨rfl | rfl, hl'⟩ hll
        exacts [absurd rfl hll, absurd ⟨hl, hl'⟩ huvU, absurd ⟨hl', hl⟩ huvU, absurd rfl hll]
      have hbU : b ∈ U ∧ b' ∈ U := by
        obtain ⟨hpU, hp | hp⟩ := hp <;> obtain ⟨hrU, hr | hr⟩ := hrS
        · exact absurd (hclique ⟨hp, hpU⟩ ⟨hr, hrU⟩ hpr) hpr'
        · rcases hp with rfl | rfl
          exacts [absurd hr.1 hpr', absurd hr.2 hpr']
        · rcases hr with rfl | rfl
          exacts [absurd hp.1.symm hpr', absurd hp.2.symm hpr']
        · rcases hcorner p hp.1 hp.2 with rfl | rfl <;> rcases hcorner r hr.1 hr.2 with rfl | rfl
          exacts [absurd rfl hpr, ⟨hpU, hrU⟩, ⟨hrU, hpU⟩, absurd rfl hpr]
      refine hpair b b' hbU.1 hbU.2 hb2 ({u, v} ∩ U) hclique ?_ ?_ ?_
      · rintro l ⟨rfl | rfl, -⟩
        exacts [hb.1, hb.2]
      · rintro l ⟨rfl | rfl, -⟩
        exacts [hb'.1, hb'.2]
      · rintro l ⟨hlU', hl | hl⟩
        · exact Or.inr ⟨hl, hlU'⟩
        · exact Or.inl (hcorner l hl.1 hl.2)
  · have hclique : C.IsClique (C.neighborSet u ∩ C.neighborSet v) := fun l hl l' hl' hll => by
      by_contra hadj
      exact hbd ⟨l, l', hll, hadj, hl, hl'⟩
    have huvU : u ∈ U ∧ v ∈ U := by
      obtain ⟨hpU, hp | hp⟩ := hp <;> obtain ⟨hrU, hr | hr⟩ := hrS
      · rcases hp with rfl | rfl <;> rcases hr with rfl | rfl
        exacts [absurd rfl hpr, ⟨hpU, hrU⟩, ⟨hrU, hpU⟩, absurd rfl hpr]
      · rcases hp with rfl | rfl
        exacts [absurd hr.1 hpr', absurd hr.2 hpr']
      · rcases hr with rfl | rfl
        exacts [absurd hp.1.symm hpr', absurd hp.2.symm hpr']
      · exact absurd (hclique hp hr hpr) hpr'
    refine hpair u v huvU.1 huvU.2 huv _ hclique (fun l hl => hl.1.symm) (fun l hl => hl.2.symm) ?_
    rintro l ⟨-, hl | hl⟩
    exacts [Or.inl hl, Or.inr hl]

end Child

variable {G F V K N : Type} [Group G] [MulAction G F] {D : SimpleGraph F} [MulAction G V]
  [MulAction G K] [MulAction G N] {σ : F → F → F → SignType}
  (𝒯 : TreeOfPieces G D σ V K N) (hD : IsInvariant G D)

/-- **No accidental parabolics.** -/
theorem noAccidental_of_cusps (e : V × V)
    (hS : IsSurfacePattern (MulAction.stabilizer G e.1) (𝒯.childGraph e.1))
    (hfree : ∀ f : Multiplicative (ℤ × ℤ) →* MulAction.stabilizer G e.1, Injective f →
      ∀ q (u : 𝒯.Child e.1), f q • u = u → q = 1)
    (hfix : ∀ g : MulAction.stabilizer G e.1, g ≠ 1 → ∀ u v w : 𝒯.Child e.1,
      g • u = u → g • v = v → g • w = w → u = v ∨ u = w ∨ v = w)
    (hcross : ∀ g : G, g ≠ 1 → g • e.1 = e.1 → g • e.2 = e.2 →
      ∀ u ∈ 𝒯.parentFaces e.1 ∩ 𝒯.parentFaces e.2, g • u ≠ u)
    (hspecial : ∀ g : MulAction.stabilizer G e.1, g ≠ 1 → (g : G) • e.2 = e.2 →
      ((∃ φ : Multiplicative (ℤ × ℤ) →* MulAction.stabilizer G e.1, Injective φ ∧ g ∈ φ.range) ∨
        𝒯.FixesPair e.1 g) →
      ∃ (a : ℕ) (n : N), a ≠ 0 ∧ 𝒯.edge n = e ∧ (g : G) ^ a • n = n)
    (hpairEdge : ∀ k k' : 𝒯.Kept e.1, 𝒯.old k.1 ∈ 𝒯.parentFaces e.2 →
      𝒯.old k'.1 ∈ 𝒯.parentFaces e.2 →
      HasCuspPair (MulAction.stabilizer G e.1) (𝒯.childGraph e.1)
        (𝒯.keptFace e.1 k) (𝒯.keptFace e.1 k') →
      ∃ n, 𝒯.edge n = e ∧ 𝒯.D'.Adj (.inl k.1) (.inr n) ∧ 𝒯.D'.Adj (.inl k'.1) (.inr n))
    (hsquare : ∀ a b c d, IsSquare D a b c d → a ∈ 𝒯.parentFaces e.1 ∩ 𝒯.parentFaces e.2 →
      b ∈ 𝒯.parentFaces e.1 ∩ 𝒯.parentFaces e.2 → c ∈ 𝒯.parentFaces e.1 ∩ 𝒯.parentFaces e.2 →
      d ∈ 𝒯.parentFaces e.1 ∩ 𝒯.parentFaces e.2 → False)
    {h : Ext hD} (hh : h ∈ 𝒯.edgeGroup hD e) (hinf : ¬IsOfFinOrder h)
    (hcusp : 𝒯.IsCuspidal hD e.1 h) :
    ∃ (c r : Ext hD) (a b : ℤ), c ∈ 𝒯.edgeGroup hD e ∧ a ≠ 0 ∧ b ≠ 0 ∧
      c * h ^ a * c⁻¹ = r ^ b ∧
      ((∃ (γ : G) (n : N), 𝒯.edge n = e ∧ γ • e.1 = e.1 ∧ γ • e.2 = e.2 ∧ γ • n = n ∧
          r = incl hD γ) ∨
        ∃ (n : N) (k k' : K), 𝒯.edge n = e ∧ k ≠ k' ∧ 𝒯.D'.Adj (.inl k) (.inr n) ∧
          𝒯.D'.Adj (.inl k') (.inr n) ∧ ¬ 𝒯.D'.Adj (.inl k) (.inl k') ∧
          r = gen hD (𝒯.old k) * gen hD (𝒯.old k')) := by
  classical
  set x := e.1
  set hx := 𝒯.isInvariant_childGraph x
  set Q : Subgroup (MulAction.stabilizer G x) :=
    (MulAction.stabilizer G e.2).comap (MulAction.stabilizer G x).subtype
  set U : Set (𝒯.Child x) :=
    {a | ∃ k : 𝒯.Kept x, 𝒯.old k.1 ∈ 𝒯.parentFaces e.2 ∧ 𝒯.keptFace x k = a}
  have hmemF : ∀ k : 𝒯.Kept x, 𝒯.old k.1 ∈ 𝒯.parentFaces e.2 →
      𝒯.old k.1 ∈ 𝒯.parentFaces e.1 ∩ 𝒯.parentFaces e.2 := fun k hk => ⟨⟨k.1, k.2, rfl⟩, hk⟩
  have hQU : ∀ g ∈ Q, ∀ a ∈ U, g • a ∈ U := by
    rintro g hg a ⟨k, hk, rfl⟩
    refine ⟨g • k, ?_, rfl⟩
    have := 𝒯.smul_mem_parentFaces (g : G) hk
    rw [show (g : G) • e.2 = e.2 from hg] at this
    change 𝒯.old ((g : G) • k.1) ∈ _
    rwa [𝒯.old_smul]
  have hU : ∀ g ∈ Q, (g • ·) ⁻¹' U = U := fun g hg => Set.ext fun a =>
    ⟨fun ha => inv_smul_smul g a ▸ hQU g⁻¹ (inv_mem hg) _ ha, hQU g hg a⟩
  set E : Subgroup (Ext hx) := Q.map (incl hx) ⊔ Subgroup.closure (gen hx '' U)
  have hE : ∀ {y}, y ∈ E ↔ y.right ∈ Q ∧ (𝒯.childGraph x).coxeterRetraction U y.left = y.left :=
    fun {y} => by
      rw [← mem_setGroup_iff_coxeterRetraction]
      exact mem_map_incl_sup_closure_gen_iff hx Q U hQU y
  set κp := 𝒯.keptToParent hD x
  set κc := 𝒯.keptToChild x
  have hle : 𝒯.edgeGroup hD e ≤ (E.comap κc).map κp := by
    refine sup_le ?_ ((Subgroup.closure_le _).2 ?_)
    · rintro _ ⟨γ, hγ, rfl⟩
      refine ⟨incl (𝒯.isInvariant_keptGraph x) ⟨γ, (Subgroup.mem_inf.1 hγ).1⟩, ?_, by simp [κp]⟩
      simp only [SetLike.mem_coe, Subgroup.mem_comap, κc, keptToChild_incl]
      exact Subgroup.mem_sup_left ⟨_, (Subgroup.mem_inf.1 hγ).2, rfl⟩
    · rintro _ ⟨_, ⟨k, k', hk, hk', rfl, hkk'⟩, rfl⟩
      refine ⟨gen (𝒯.isInvariant_keptGraph x) ⟨k, hk⟩, ?_, by simp [κp]⟩
      simp only [SetLike.mem_coe, Subgroup.mem_comap, κc, keptToChild_gen]
      exact Subgroup.mem_sup_right (Subgroup.subset_closure
        ⟨_, ⟨⟨k, hk⟩, ⟨k', hk', hkk'⟩, rfl⟩, rfl⟩)
  have hge : E ≤ ((𝒯.edgeGroup hD e).comap κp).map κc := by
    refine sup_le ?_ ((Subgroup.closure_le _).2 ?_)
    · rintro _ ⟨g, hg, rfl⟩
      refine ⟨incl (𝒯.isInvariant_keptGraph x) g, ?_, by simp [κc]⟩
      simp only [SetLike.mem_coe, Subgroup.mem_comap, κp, keptToParent_incl]
      exact Subgroup.mem_sup_left ⟨_, Subgroup.mem_inf.2 ⟨g.2, hg⟩, rfl⟩
    · rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      refine ⟨gen (𝒯.isInvariant_keptGraph x) k, ?_, by simp [κc]⟩
      simp only [SetLike.mem_coe, Subgroup.mem_comap, κp, keptToParent_gen]
      obtain ⟨k', hk', hkk'⟩ := hk
      exact Subgroup.mem_sup_right (Subgroup.subset_closure
        ⟨_, ⟨k.1, k', k.2, hk', rfl, hkk'⟩, rfl⟩)
  obtain ⟨z, hzE, rfl⟩ := hle hh
  obtain ⟨f, n, hn, hf, hmem⟩ := (𝒯.isCuspidal_keptToParent_iff hD).1 hcusp
  obtain ⟨c, m, hcU, hm, hcase⟩ := exists_conj_pow_eq_of_cusps hS
    (fun g k hk hgk => Subtype.ext (𝒯.torsionFree (g : G) k hk (by
      simpa using congrArg Subtype.val hgk))) hfree hfix Q hU
    (fun g hg hg1 a ⟨k, hk, hka⟩ h => hcross (g : G) (fun e1 => hg1 (Subtype.ext e1)) g.2 hg _
      (hmemF k hk) (by
        subst hka
        rw [← 𝒯.old_smul]
        exact congrArg 𝒯.old (Sum.inl_injective (congrArg Subtype.val h))))
    (by
      rintro a b c d ⟨hab, hbc, hcd, hda, hac, hbd, hac', hbd'⟩ ⟨ka, ha, rfl⟩ ⟨kb, hb, rfl⟩
        ⟨kc, hc, rfl⟩ ⟨kd, hd, rfl⟩
      have hadj : ∀ {k k' : 𝒯.Kept x},
          (𝒯.childGraph x).Adj (𝒯.keptFace x k) (𝒯.keptFace x k') ↔
            D.Adj (𝒯.old k.1) (𝒯.old k'.1) := fun {k k'} => 𝒯.adj_old (k.2.trans k'.2.symm)
      exact hsquare (𝒯.old ka.1) (𝒯.old kb.1) (𝒯.old kc.1) (𝒯.old kd.1)
        ⟨hadj.1 hab, hadj.1 hbc, hadj.1 hcd, hadj.1 hda,
          fun h => hac (congrArg _ (Subtype.ext (𝒯.old_injective (ka.2.trans kc.2.symm) h))),
          fun h => hbd (congrArg _ (Subtype.ext (𝒯.old_injective (kb.2.trans kd.2.symm) h))),
          fun h => hac' (hadj.2 h), fun h => hbd' (hadj.2 h)⟩
        (hmemF ka ha) (hmemF kb hb) (hmemF kc hc) (hmemF kd hd))
    (hE.1 hzE).1 (hE.1 hzE).2
    (fun hfin => hinf (by
      obtain ⟨j, hj, hj1⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
      refine isOfFinOrder_iff_pow_eq_one.2 ⟨j, hj, ?_⟩
      rw [← map_pow, (injective_iff_map_eq_one κc).1 (𝒯.keptToChild_injective x) (z ^ j)
        (by rwa [map_pow]),
        map_one]))
    hf hn hmem
  obtain ⟨c₀, hc₀, hcc⟩ := hge ((hE (y := inl c)).2 ⟨by simp, by simpa using hcU⟩)
  have hback : ∀ {s : Ext (𝒯.isInvariant_keptGraph x)}, inl c * κc z ^ m * (inl c)⁻¹ = κc s →
      κp c₀ * κp z ^ m * (κp c₀)⁻¹ = κp s := fun {s} h => by
    rw [← hcc, ← map_pow, ← map_inv, ← map_mul, ← map_mul] at h
    rw [← 𝒯.keptToChild_injective x h, map_mul, map_mul, map_inv, map_pow]
  rcases hcase with ⟨g, hgQ, hg1, heq, hcase⟩ | ⟨p, u, v, hp, ⟨k, hk, rfl⟩, ⟨k', hk', rfl⟩,
    huv, heq⟩
  · obtain ⟨a, n', ha, hn', hfix'⟩ := hspecial g hg1 hgQ (hcase.imp_right fun
      ⟨u, v, huv, hadj, hu, hv⟩ =>
        ⟨u, v, huv, hadj, congrArg Subtype.val hu, congrArg Subtype.val hv⟩)
    refine ⟨κp c₀, incl hD ((g : G) ^ a), (m * a : ℕ), 1, hc₀,
      Int.natCast_ne_zero.2 (Nat.mul_ne_zero hm ha), one_ne_zero, ?_,
      Or.inl ⟨_, n', hn', ?_, ?_, hfix', rfl⟩⟩
    · have h' := hback (s := incl (𝒯.isInvariant_keptGraph x) g) (by simpa [κc] using heq)
      rw [zpow_one, map_pow, zpow_natCast, pow_mul, ← conj_pow, h']
      simp [κp]
    · exact (pow_mem (show (g : G) ∈ MulAction.stabilizer G x from g.2) a :)
    · exact (pow_mem (show (g : G) ∈ MulAction.stabilizer G e.2 from hgQ) a :)
  · obtain ⟨n', hn', hkn, hkn'⟩ := hpairEdge k k' hk hk' huv
    refine ⟨κp c₀, gen hD (𝒯.old k.1) * gen hD (𝒯.old k'.1), (m : ℤ), p, hc₀,
      Int.natCast_ne_zero.2 hm, hp, ?_,
      Or.inr ⟨n', k.1, k'.1, hn', fun h => huv.1 (congrArg _ (Subtype.ext h)), hkn, hkn',
        huv.2.1, rfl⟩⟩
    have h' := hback (s := (gen (𝒯.isInvariant_keptGraph x) k *
      gen (𝒯.isInvariant_keptGraph x) k') ^ p) (by simpa [κc, map_zpow] using heq)
    rw [zpow_natCast, h', map_zpow]
    simp [κp]

end Manifold3.Pattern.TreeOfPieces

end
