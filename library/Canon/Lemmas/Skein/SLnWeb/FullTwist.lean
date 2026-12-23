/-
Isotopies in which half-edges pass each other, together with the relations of the source.
-/
import Canon.Lemmas.Skein.MullerShift.HalfDiscChart
import Canon.Lemmas.Skein.SLnCut.AvoidBox
import Canon.Lemmas.Skein.SLnCut.StackPosition
import Canon.Lemmas.Skein.SLnCut.VertexValue
import Canon.Lemmas.Skein.SLnSkein.LinearDescent
import Canon.Lemmas.Skein.SLnWeb.StarPassage

/-!
# Half-edges that pass each other undo a full twist

A star at a wall is isotopic, through webs whose half-edges may pass each other, to the star whose
edges leave the vertex one place further on.  By the relations at the walls the values of the two
stars differ by the value of a full twist of the framing.  So this isotopy contradicts the
relations.

## Main results

* `Skein.FramedWeb.twist_smul_eq_of_isotopic_univ`: if webs that are isotopic through all webs have
  equal values, then a full twist has the value `1`.
-/

open scoped Manifold ContDiff Topology
open Set Real

noncomputable section

namespace Skein

namespace WallTangle

open WebPicture Garside.Perm

/-- A rotation moves one point past all others. -/
theorem invCount_finRotate (m : ℕ) : invCount (finRotate (m + 1)) = m := by
  have hr : ∀ i : Fin m, finRotate (m + 1) i.castSucc = i.succ := fun i => by
    rw [finRotate_apply, Fin.coeSucc_eq_succ]
  have h : inversions (finRotate (m + 1)) =
      Finset.univ.image fun i : Fin m => (i.castSucc, Fin.last m) := by
    ext ⟨i, j⟩
    rw [mem_inversions]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (h1.trans_le j.le_last).ne
      refine ⟨i, rfl, by_contra fun hj => ?_⟩
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 (Ne.symm hj)
      rw [hr, hr] at h2
      exact absurd h2 (Fin.succ_lt_succ_iff.2 (Fin.castSucc_lt_castSucc_iff.1 h1)).asymm
    · rintro ⟨k, rfl, rfl⟩
      exact ⟨k.castSucc_lt_last, by rw [finRotate_last, hr]; exact k.succ_pos⟩
  rw [invCount, h, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  exact fun i j hij => Fin.castSucc_injective m (congrArg Prod.fst hij)

variable {R : Type*} [CommRing R] {v : Rˣ} {m : ℕ}

/-- The factor of `m` exchanges of heights is inverse to the value of a full twist. -/
theorem exchangeFactor_pow_mul (m : ℕ) (v : Rˣ) :
    exchangeFactor (m + 1) v ^ m * ((-1) ^ m * (v ^ 2) ^ ((m + 1) ^ 2 - 1)) = 1 := by
  have h : (m + 1) ^ 2 - 1 = (m + 2) * m := Nat.sub_eq_of_eq_add (by ring)
  rw [h, pow_mul, ← mul_pow, ← mul_pow]
  refine (congrArg (· ^ m) ?_).trans (one_pow m)
  rw [exchangeFactor, SLnSkein.qParam, inv_neg, mul_neg, neg_mul, neg_mul, one_mul, mul_neg,
    neg_neg, ← pow_mul, inv_pow, ← mul_inv, ← pow_add, inv_mul_eq_one]
  congr 1
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {o : Manifold.Orientation I S} {nC nE : ℕ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {ψ : EuclideanHalfSpace 2 → S}
  {f : ℝ → ℝ} {loc : Fin 0 → Fin nE × Bool} {δ line : Fin 0 → ℝ} {M : Type*} [AddCommGroup M]
  [Module R M]

/-- **A star and the star with its edges moved on by one place differ by a full twist.**  If a
linear map takes equal values on them, then it does not see the value of a full twist. -/
theorem IsBase.twist_smul_eq (hB : IsBase o ψ f (m + 1) c e loc δ line)
    (s : Fin nE → Bool → Fin (m + 1)) {b : Bool} {T₀ : Data (m + 1) 0 0}
    (h₀ : IsTangle (fun i => (loc i).2) line T₀)
    {hT : IsTangle (fun i => (loc i).2) line (spreadStar (m + 1) b (strandPos (m + 1)) id)}
    {hT' : IsTangle (fun i => (loc i).2) line (spreadStar (m + 1) b
      (strandPos (m + 1) ∘ (finRotate (m + 1)).symm) (finRotate (m + 1)).symm)}
    (ε : StatedSLnSkein (m + 1) o R v →ₗ[R] M)
    (h : ε (StatedSLnSkein.mk o R v (hB.plug s hT)) = ε (StatedSLnSkein.mk o R v (hB.plug s hT'))) :
    ((-1) ^ m * (((v ^ 2) ^ ((m + 1) ^ 2 - 1) : Rˣ) : R)) •
        ε (StatedSLnSkein.mk o R v (hB.plug s h₀)) =
      ε (StatedSLnSkein.mk o R v (hB.plug s h₀)) := by
  have hi : invCount (finRotate (m + 1)).symm = m :=
    (invCount_inv (finRotate (m + 1))).trans (invCount_finRotate m)
  obtain ⟨d, hd⟩ : ∃ d, m + d = (m + 1).choose 2 := by
    have := invCount_le (finRotate (m + 1))
    rw [invCount_finRotate] at this
    exact (Nat.exists_eq_add_of_le this).imp fun _ h => h.symm
  have h1 := hB.mk_plug_spread_perm (R := R) (v := v) s b h₀ (m + d) 1
    (by rw [invCount_one, zero_add, hd]) id hT
  have h2 := hB.mk_plug_spread_perm (R := R) (v := v) s b h₀ d (finRotate (m + 1)).symm
    (by rw [hi, hd]) id hT'
  obtain ⟨w, hw⟩ : ∃ w : Rˣ, starValue v id = (w : R) :=
    ⟨_, starValue_perm (v := v) (1 : Equiv.Perm (Fin (m + 1)))⟩
  set y := ε (StatedSLnSkein.mk o R v (hB.plug s h₀))
  replace h := (congrArg ε h1).symm.trans (h.trans (congrArg ε h2))
  rw [map_smul, map_smul, hw, ← Units.val_mul, ← Units.val_mul] at h
  have h3 : exchangeFactor (m + 1) v ^ m • y = y := by
    refine smul_left_cancel (exchangeFactor (m + 1) v ^ d * w) (Eq.trans ?_ h)
    rw [smul_smul, mul_right_comm, ← pow_add, add_comm d]
    rfl
  have h4 : (-1) ^ m * (((v ^ 2) ^ ((m + 1) ^ 2 - 1) : Rˣ) : R) =
      ((exchangeFactor (m + 1) v ^ m)⁻¹ : Rˣ) := by
    rw [← eq_inv_of_mul_eq_one_right (exchangeFactor_pow_mul m v)]
    push_cast
    rfl
  rw [h4]
  exact inv_smul_eq_iff.2 h3.symm

end WallTangle

/-- An isotopy through some webs is an isotopy through all webs. -/
theorem OrderedWeb.Isotopic.isotopic_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] {n : ℕ} {A : Set (OrderedWeb I S n)}
    {P P' : OrderedWeb I S n} (h : OrderedWeb.Isotopic A P P') : P.Isotopic univ P' :=
  Relation.EqvGen.mono (fun _ _ ⟨nC, nE, c, e, s, τ, hc, he, hA, h0⟩ =>
    ⟨nC, nE, c, e, s, τ, hc, he, fun u hu => (hA u hu).imp fun _ h => ⟨trivial, h.2⟩, h0⟩) _ _ h

namespace FramedWeb

open WallTangle WebPicture

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {n : ℕ}

/-- **Every web can be lowered below the standard box at a wall**, where it leaves room for another
web. -/
theorem exists_isotopic_plug_empty {ψ : EuclideanHalfSpace 2 → S} (hψ : IsOrientedHalfDisc o ψ)
    (W : FramedWeb (𝓡∂ 2) S n) :
    ∃ (nC nE : ℕ) (c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (s : Fin nE → Bool → Fin n)
      (hB : IsBase o ψ id n c e (Fin.elim0 : Fin 0 → Fin nE × Bool) Fin.elim0 Fin.elim0)
      (T₀ : Data n 0 0) (h₀ : IsTangle (fun i => ((Fin.elim0 : Fin 0 → Fin nE × Bool) i).2)
        Fin.elim0 T₀), W.Isotopic (hB.plug s h₀) := by
  let g : ℝ → ℝ := fun x => -Real.exp (-x) - 3
  have hg : ContDiff ℝ ∞ g := contDiff_neg_exp_neg.1.sub contDiff_const
  have hg' : ∀ x, 0 < deriv g x := fun x => by
    rw [deriv_sub_const]
    exact contDiff_neg_exp_neg.2 x
  obtain ⟨nC, nE, c, e, s, hp, hf, hv, hs⟩ := (W.mapHeight g hg hg').exists_param
  have hlow : ∀ z ∈ (W.mapHeight g hg hg').carrier, z.2 ∉ Icc (-3 : ℝ) 3 := fun z hz h => by
    obtain ⟨x, hx⟩ := snd_mem_range_of_mem_carrier_mapHeight W hg hg' hz
    have h1 : -Real.exp (-x) - 3 = z.2 := hx
    linarith [Real.exp_pos (-x), h.1]
  have hc : ∀ i t, (c i t).proj.2 ∉ Icc (-3 : ℝ) 3 := fun i t =>
    hlow _ ((mem_carrier_iff_of_frames_eq hf).2 (.inl ⟨i, t, rfl⟩))
  have he : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (e j t).proj.2 ∉ Icc (-3 : ℝ) 3 := fun j t ht =>
    hlow _ ((mem_carrier_iff_of_frames_eq hf).2 (.inr ⟨j, t, ht, rfl⟩))
  have hbox : ∀ x ∈ box, ∀ z : S × ℝ, z = Prod.map ψ id (modelPoint x) → z.2 ∈ Icc (-3 : ℝ) 3 := by
    rintro x hx _ rfl
    exact abs_le.1 hx.2.2
  have hB : IsBase o ψ id n c e (Fin.elim0 : Fin 0 → Fin nE × Bool) Fin.elim0 Fin.elim0 :=
    { param := hp
      halfDisc := hψ
      height := ⟨contDiff_id, fun x => by simp⟩
      loc_injective := fun i => i.elim0
      pos := fun i => i.elim0
      lt_half := fun i => i.elim0
      germ := fun i => i.elim0
      edge_mem_box := fun j t ht x hx h => absurd (hbox x hx _ h) (he j t ht)
      window_mem_box := fun i => i.elim0
      circle_notMem_box := fun i t x hx h => hc i t (hbox x hx _ h)
      height_notMem := fun x _ _ _ => by
        rw [image_id]
        exact he x.1 _ (endTime_mem x.2) }
  have h₀ := isTangle_level (side := fun i => ((Fin.elim0 : Fin 0 → Fin nE × Bool) i).2)
    (line := Fin.elim0) (a := Fin.elim0) (h := Fin.elim0) (st := (Fin.elim0 : Fin 0 → Fin n))
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
  have h1 : hB.plug s h₀ = W.mapHeight g hg hg' := by
    refine FramedWeb.ext ?_ ?_ (funext fun l => ?_) <;> simp only [IsBase.plug]
    · rw [hB.webFrames_plug h₀, outerFrames_eq_webFrames, hf, union_eq_left]
      rintro _ ⟨x, hx, -⟩
      obtain ⟨i | i, -⟩ := mem_iUnion.1 hx <;> exact i.elim0
    · rw [hB.webVertices_plug h₀, outerVertices_eq_webVertices, hv, union_eq_left]
      rintro _ ⟨_, ⟨⟨i | i, -⟩, -⟩, -⟩ <;> exact i.elim0
    · rw [hB.webStates_plug h₀, outerStates_eq_webStates, hs, union_eq_left]
      rintro _ ⟨_, ⟨⟨i | i, -⟩, -⟩, -⟩ <;> exact i.elim0
  exact ⟨nC, nE, c, e, s, hB, _, h₀, h1 ▸ isotopic_mapHeight W hg hg'⟩

variable {R : Type*} [CommRing R] {v : Rˣ} [T2Space S] {M : Type*} [AddCommGroup M] [Module R M]

/-- **Isotopy through all `n`-webs contradicts the relations of the source.**  Let a function on the
stated webs of a surface with boundary satisfy the relations, and let it have equal values on webs
that are isotopic through all `n`-webs, in which half-edges may pass each other.  Then its values do
not change when they are multiplied by the value `(-1)^(n-1) q^((n²-1)/n)` of a full twist.  So over
a field in which this is not `1` the function is zero. -/
theorem twist_smul_eq_of_isotopic_univ (hS : ((𝓡∂ 2).boundary S).Nonempty)
    {f : FramedWeb (𝓡∂ 2) S n → M}
    (hrel : ∀ c ∈ interiorRelators n o (v ^ 2) ∪ wallRelators n o v,
      (c.sum fun W r => r • f W) = 0)
    (hiso : ∀ P P' : {P : OrderedWeb (𝓡∂ 2) S n // P.IsCounterclockwise o},
      P.1.Isotopic univ P'.1 → f (OrderedWeb.toFramedWeb P) = f (OrderedWeb.toFramedWeb P'))
    (W : FramedWeb (𝓡∂ 2) S n) :
    ((-1) ^ (n - 1) * (((v ^ 2) ^ (n ^ 2 - 1) : Rˣ) : R)) • f W = f W := by
  obtain rfl | ⟨m, rfl⟩ : n = 0 ∨ ∃ m, n = m + 1 := by
    cases n
    exacts [.inl rfl, .inr ⟨_, rfl⟩]
  · simp
  obtain ⟨x, hx⟩ := hS
  obtain ⟨ψ, hψ, -⟩ := exists_isOrientedHalfDisc_subset o hx Filter.univ_mem
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hf : ∀ W W' : FramedWeb (𝓡∂ 2) S (m + 1), W.Isotopic W' → f W = f W' := fun W W' h => by
    obtain ⟨P, rfl⟩ := OrderedWeb.surjective_toFramedWeb hE o _ W
    obtain ⟨P', rfl⟩ := OrderedWeb.surjective_toFramedWeb hE o _ W'
    exact hiso P P' (OrderedWeb.Isotopic.isotopic_univ
      ((OrderedWeb.isotopic_toFramedWeb_iff hE P P').1 h))
  obtain ⟨ε, hε⟩ := StatedSLnSkein.exists_linearMap_of_invariant f hf hrel
  obtain ⟨nC, nE, c, e, s, hB, T₀, h₀, hW⟩ := exists_isotopic_plug_empty hψ W
  obtain ⟨P, P', h, hP, hP'⟩ := exists_isotopic_univ_plug_star hB s true
    (fun a => (abs_strandPos_lt_one a).le) (strandPos_injective (m + 1)) id
  rw [hf _ _ hW, ← hε]
  exact hB.twist_smul_eq s h₀ ε (by rw [hε, hε, ← hP, hiso P P' h, hP'])

end FramedWeb

end Skein
