import Canon.Lemmas.Tangle.Higher.Colimit.EquivalenceFrame
import Canon.Lemmas.Tangle.Higher.Colimit.Mix
import Canon.Lemmas.Tangle.Higher.Colimit.TangFamily
import Canon.Tangle.Higher.Stabilisation

/-!
# Moving a thin family of tangles into spare coordinates

The points of a thin family of tangles move, at the time `moveTime`, to the centres of the
standard gaps in the coordinates before `q` and to their squashed coordinates shifted by `q`;
the intervals move along to the standard ones.  The points stay in the gaps of their cells, so
the moved family is a family of bordisms cut in all directions.

## Main definitions and results

* `HigherTangle.Bridge.centre σ x`, `HigherTangle.Bridge.movedHead`: the moved coordinates.
* `HigherTangle.Bridge.movedBord`: the moved family of bordisms.
-/

open Filter Topology
open scoped ContDiff

namespace HigherTangle.Bridge

open HigherBord

variable {M k l q : ℕ} {K : Fin (M + k) → ℕ}

/-- The centres of the standard gaps of a cell, padded with zeros. -/
noncomputable def centreOf (c : ∀ i : Fin M, Fin (K (Fin.castAdd k i))) (i : ℕ) : ℝ :=
  if h : i < M then 4 * ((c ⟨i, h⟩ : ℕ) : ℝ) else 0

/-- The centres of the standard gaps of the cell of a point. -/
noncomputable def centre (σ : TangSimplex 0 M k K l) (x : Total 0 (M + k) l) : ℕ → ℝ :=
  open Classical in if h : x ∈ σ.M then centreOf (σ.existsUnique_piece h).choose else 0

/-- The centres at a point of a piece. -/
theorem centre_eq {σ : TangSimplex 0 M k K l} {x : Total 0 (M + k) l}
    {c : ∀ i : Fin M, Fin (K (Fin.castAdd k i))} (hx : x ∈ σ.piece c) :
    centre σ x = centreOf c := by
  rw [centre, dif_pos hx.1]
  exact congrArg centreOf ((σ.existsUnique_piece hx.1).unique
    (σ.existsUnique_piece hx.1).choose_spec.1 hx)

/-- The moved first coordinates of a point. -/
noncomputable def movedHead (q : ℕ) (σ : TangSimplex 0 M k K l) (c : Fin (l + 1) → ℝ)
    (y : Total M k l) : Fin M → ℝ :=
  mixFin q (moveTime c y.2.2) (centre σ (joinTotal y)) (squash ∘ squash) M M y.1

/-- The intervals move to the standard ones in the first `M` directions. -/
noncomputable def movedIntervals (σ : TangSimplex 0 M k K l) (c : Fin (l + 1) → ℝ) :
    ∀ i, IntSimplex (K i) l :=
  Fin.addCases (motive := fun i => IntSimplex (K i) l)
    (fun i => IntSimplex.conv (fun j => 2 * c j) (σ.I (Fin.castAdd k i)) (standardIntervals _ l))
    fun j => σ.I (Fin.natAdd M j)

/-- The moved intervals of a direction in which nothing is cut. -/
theorem movedIntervals_castAdd (σ : TangSimplex 0 M k K l) (c : Fin (l + 1) → ℝ) (i : Fin M) :
    movedIntervals σ c (Fin.castAdd k i) =
      IntSimplex.conv (fun j => 2 * c j) (σ.I (Fin.castAdd k i)) (standardIntervals _ l) := by
  simp [movedIntervals]

/-- The intervals of the last directions do not move. -/
theorem movedIntervals_natAdd (σ : TangSimplex 0 M k K l) (c : Fin (l + 1) → ℝ) (j : Fin k) :
    movedIntervals σ c (Fin.natAdd M j) = σ.I (Fin.natAdd M j) := by
  simp [movedIntervals]

/-- Padding a vector that vanishes from `M - q` on commutes with the move. -/
theorem extendZero_mixFin_self (hqM : q ≤ M) (t : ℝ) (w : ℕ → ℝ) {φ : ℝ → ℝ} (hφ0 : φ 0 = 0)
    {x : Fin M → ℝ} (hx : ∀ i : Fin M, M ≤ q + i → x i = 0) :
    extendZero M (mixFin q t w φ M M x) = mix q t w φ (extendZero M x) := by
  funext i
  by_cases hi : i < M
  · exact dif_pos hi
  · rw [extendZero_of_le _ (not_lt.1 hi)]
    have h0 : extendZero M x (i - q) = 0 := by
      by_cases hi' : i - q < M
      · exact (dif_pos hi').trans (hx ⟨i - q, hi'⟩ (by simp only; omega))
      · exact extendZero_of_le _ (not_lt.1 hi')
    simp [mix, extendZero_of_le x (not_lt.1 hi), h0, hφ0, show ¬ i < q by omega]

/-- The first coordinates of a joined vector. -/
theorem euclid_addCases_castAdd (u : Fin M → ℝ) (v : Fin k → ℝ) (i : Fin M) :
    euclid 0 (M + k) (0, (Fin.addCases u v : Fin (M + k) → ℝ)) (Sum.inr (Fin.castAdd k i)) = u i :=
  Fin.addCases_left (motive := fun _ => ℝ) (left := u) (right := v) i

/-- The last coordinates of a joined vector. -/
theorem euclid_addCases_natAdd (u : Fin M → ℝ) (v : Fin k → ℝ) (j : Fin k) :
    euclid 0 (M + k) (0, (Fin.addCases u v : Fin (M + k) → ℝ)) (Sum.inr (Fin.natAdd M j)) = v j :=
  Fin.addCases_right (motive := fun _ => ℝ) (left := u) (right := v) j

/-- A linear map injective on a subspace becomes injective after adding one that vanishes there. -/
theorem exists_add_injective {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (A : V →ₗ[ℝ] V) (S : Submodule ℝ V) (hA : ∀ v ∈ S, A v = 0 → v = 0) :
    ∃ N : V →ₗ[ℝ] V, (∀ v ∈ S, N v = 0) ∧ Function.Injective (A + N) := by
  obtain ⟨C, hC⟩ := S.exists_isCompl
  obtain ⟨D, hD⟩ := (S.map A).exists_isCompl
  have hAS : Function.Injective (A.comp S.subtype) := (injective_iff_map_eq_zero _).2
    fun v hv => Subtype.ext (hA v v.2 hv)
  have h1 : Module.finrank ℝ (S.map A) = Module.finrank ℝ S := by
    rw [← LinearMap.finrank_range_of_inj hAS, LinearMap.range_comp, Submodule.range_subtype]
  have h2 := Submodule.finrank_add_eq_of_isCompl hC
  have h3 := Submodule.finrank_add_eq_of_isCompl hD
  let e : C ≃ₗ[ℝ] D := LinearEquiv.ofFinrankEq C D (by omega)
  let π : V →ₗ[ℝ] C := Submodule.projectionOnto C S hC.symm
  refine ⟨(D.subtype.comp (e.toLinearMap.comp π)) - A.comp (C.subtype.comp π),
    fun v hv => ?_, (injective_iff_map_eq_zero _).2 fun v hv => ?_⟩
  · have : π v = 0 := Submodule.projectionOnto_apply_right hC.symm ⟨v, hv⟩
    simp [this]
  · have hd : v - (π v : V) ∈ S := by
      have hz : π (v - (π v : V)) = 0 := by
        rw [map_sub, Submodule.projectionOnto_apply_left hC.symm (π v), sub_self]
      exact (Submodule.projectionOnto_apply_eq_zero_iff hC.symm).1 hz
    have hv' : A (v - (π v : V)) + (e (π v) : V) = 0 := by
      rw [← hv]
      simp [map_sub]
      abel
    have hmem : A (v - (π v : V)) ∈ S.map A ⊓ D := by
      refine ⟨Submodule.mem_map_of_mem hd, ?_⟩
      rw [eq_neg_of_add_eq_zero_left hv']
      exact D.neg_mem (e (π v)).2
    rw [hD.inf_eq_bot, Submodule.mem_bot] at hmem
    rw [hmem, zero_add, Submodule.coe_eq_zero, e.map_eq_zero_iff] at hv'
    have := hA _ hd hmem
    rwa [hv', Submodule.coe_zero, sub_zero] at this

variable {σ : TangSimplex 0 M k K l} (h : IsThin σ q) (c : Fin (l + 1) → ℝ)
  (hqM : q ≤ M) (hK : ∀ i : Fin M, q ≤ (i : ℕ) → K (Fin.castAdd k i) = 1)

include h

/-- The first coordinates of a thin family vanish from `M - q` on. -/
theorem IsThin.headTotal_eq_zero {y : Total M k l} (hy : y ∈ headTotal '' σ.M) (i : Fin M)
    (hi : M ≤ q + i) : y.1 i = 0 := by
  obtain ⟨x, hx, rfl⟩ := hy
  exact h.point x hx i hi

omit h in
/-- The move of the first coordinates is smooth in the ambient space near every point of a
piece. -/
theorem exists_movedHead_extension :
    ∃ τ : (Fin (l + 1) → ℝ) → ℝ, ContDiff ℝ ∞ τ ∧ ∀ s : ExtSimplex l, τ s.1 = moveTime c s := by
  obtain ⟨τ, hτ, hτs⟩ := isSmooth_moveTime c
  exact ⟨τ, hτ, hτs⟩

include hqM

omit hqM in
/-- **The local form of the move**: near a point of the family it is a smooth map whose
derivative is injective in the first coordinates, and it is the shifting derivative on the
vectors that vanish from `M - q` on. -/
theorem exists_movedHead_local {y : Total M k l} (hy : y ∈ headTotal '' σ.M) :
    ∃ G : Ambient M k l → Fin M → ℝ, ContDiff ℝ ∞ G ∧
      (∀ u, fderiv ℝ G y.toAmbient (u, 0, 0) = 0 → u = 0) ∧
      (∀ᶠ z in 𝓝[headTotal '' σ.M] y, movedHead q σ c z = G z.toAmbient) ∧
      ∀ (u : Fin M → ℝ) (v : Fin k → ℝ), (∀ i : Fin M, M ≤ q + i → u i = 0) →
        ∀ i, fderiv ℝ G y.toAmbient (u, v, 0) i =
          shiftLin M k q (moveTime c y.2.2) (fun j => deriv (squash ∘ squash) (extendZero M y.1 j))
            (euclid 0 (M + k) (0, Fin.addCases u v)) (Sum.inr (Fin.castAdd k i)) := by
  obtain ⟨τ, hτ, hτs⟩ := exists_movedHead_extension c
  obtain ⟨x, hx, rfl⟩ := hy
  obtain ⟨cx, hcx, -⟩ := σ.existsUnique_piece hx
  have hφ : ContDiff ℝ ∞ (squash ∘ squash) := contDiff_squash.comp contDiff_squash
  have hν : ∀ i, ContDiff ℝ ∞ fun _ : Fin (l + 1) → ℝ => centreOf cx i := fun i => contDiff_const
  let G₀ : Ambient M k l → Fin M → ℝ := fun e =>
    mixFin q (τ e.2.2) (centreOf cx) (squash ∘ squash) M M e.1
  have hG₀ : ContDiff ℝ ∞ G₀ := contDiff_mixFin (ν := fun _ => centreOf cx) hτ hν hφ
  set e₀ := (headTotal x).toAmbient
  have hτ0 : τ e₀.2.2 = moveTime c x.2.2 := hτs _
  have key : ∀ (u : Fin M → ℝ) (v : Fin k → ℝ) (i : Fin M), fderiv ℝ G₀ e₀ (u, v, 0) i =
      shiftLin M k q (moveTime c x.2.2)
        (fun j => deriv (squash ∘ squash) (extendZero M (headTotal x).1 j))
        (euclid 0 (M + k) (0, Fin.addCases u v)) (Sum.inr (Fin.castAdd k i)) := by
    intro u v i
    have hu : ∀ j : Fin M, euclid 0 (M + k) (0, (Fin.addCases u v : Fin (M + k) → ℝ))
        (Sum.inr (Fin.castAdd k j)) = u j := fun j => euclid_addCases_castAdd u v j
    rw [mixFin_fderiv_apply (ν := fun _ => centreOf cx) hτ hν hφ e₀ u v i, hτ0,
      shiftLin_castAdd, shiftCoord, hu, extendZero_val]
    by_cases hi : (i : ℕ) < q
    · simp [hi, not_le.2 hi]
    · rw [if_neg hi, if_pos (not_lt.1 hi), hu]
      exact congrArg (fun z => (1 - moveTime c x.2.2) * u i + moveTime c x.2.2 *
        (deriv (squash ∘ squash) (extendZero M e₀.1 ((i : ℕ) - q)) * z))
          (dif_pos (show (i : ℕ) - q < M by omega))
  let S : Submodule ℝ (Fin M → ℝ) :=
    { carrier := {u | ∀ i : Fin M, M ≤ q + i → u i = 0}
      add_mem' := fun ha hb i hi => by simp [ha i hi, hb i hi]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun r a ha i hi => by simp [ha i hi] }
  let D : (Fin M → ℝ) →ₗ[ℝ] Fin M → ℝ :=
    (fderiv ℝ G₀ e₀ : Ambient M k l →ₗ[ℝ] Fin M → ℝ) ∘ₗ LinearMap.inl ℝ _ _
  obtain ⟨N, hNS, hN⟩ := exists_add_injective D S fun u hu hDu => by
    have h0 := eq_zero_of_shiftLin (M := M) (k := k) (q := q)
      (euclid 0 (M + k) (0, (Fin.addCases u 0 : Fin (M + k) → ℝ)))
      (fun j => deriv_squash_squash_pos (extendZero M (headTotal x).1 j)) (moveTime_mem c x.2.2)
      ?_ fun i hi => (euclid_addCases_castAdd u 0 i).trans (hu i hi)
    · funext i
      have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 0 ⊕ Fin (M + k)) =>
        z (Sum.inr (Fin.castAdd k i))) h0
      exact ((Fin.addCases_left (motive := fun _ => ℝ) (left := u) (right := 0) i).symm.trans h2 :)
    · ext a
      rcases a with a | a
      · exact a.elim0
      induction a using Fin.addCases with
      | left i => exact (key u 0 i).symm.trans (congrFun hDu i)
      | right j => exact (shiftLin_natAdd _ j).trans (euclid_addCases_natAdd u 0 j)
  let N' : Ambient M k l →L[ℝ] Fin M → ℝ :=
    (LinearMap.toContinuousLinearMap N).comp (ContinuousLinearMap.fst ℝ _ _)
  have hd : ∀ e, fderiv ℝ (fun e => G₀ e + N' e) e₀ e = fderiv ℝ G₀ e₀ e + N e.1 := fun e => by
    rw [fderiv_fun_add (hG₀.differentiable (by simp) _) N'.differentiableAt, N'.fderiv]
    rfl
  refine ⟨fun e => G₀ e + N' e, hG₀.add N'.contDiff, fun u hu => ?_, ?_, fun u v hu i => ?_⟩
  · rw [hd] at hu
    exact hN ((hu.trans (map_zero (D + N)).symm) : (D + N) u = (D + N) 0)
  · have hnear : ∀ᶠ z in 𝓝 (headTotal x), ∀ i : Fin M,
        (σ.I (Fin.castAdd k i)).InGap (cx i) z.2.2 (z.1 i) := by
      refine eventually_all.2 fun i => ?_
      have hz : Continuous fun z : Total M k l => z.1 i := (continuous_apply i).comp continuous_fst
      have hs : Continuous fun z : Total M k l => z.2.2 := continuous_snd.comp continuous_snd
      exact ((isOpen_lt (((σ.I _).continuous_b _).comp hs) hz).inter
        (isOpen_lt hz (((σ.I _).continuous_a _).comp hs))).mem_nhds (hcx.2 i)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnear] with z hz hzc
    have h0 := h.headTotal_eq_zero hz
    obtain ⟨x', hx', rfl⟩ := hz
    rw [movedHead, joinTotal_headTotal, centre_eq (c := cx) ⟨hx', fun i => hzc i⟩]
    simp [G₀, N', hNS _ h0, hτs, Total.toAmbient]
  · rw [hd, hNS u hu, add_zero]
    exact key u v i

omit hqM in
/-- The moved points determine the points. -/
theorem injOn_movedHead (hqM : q ≤ M) :
    Set.InjOn (fun y : Total M k l => ((movedHead q σ c y, y.2) : Total M k l))
      (headTotal '' σ.M) := by
  intro y hy y' hy' he
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
  have e1 := congrArg (extendZero M) h1
  simp only [movedHead] at e1
  rw [extendZero_mixFin_self hqM _ _ squash_squash_zero (h.headTotal_eq_zero hy),
    extendZero_mixFin_self hqM _ _ squash_squash_zero (h.headTotal_eq_zero hy'), h2] at e1
  refine Prod.ext (extendZero_injective M (eq_of_mix_eq (r := M) (moveTime_mem c _)
    strictMono_squash_squash (fun i hi => by
      rw [extendZero_of_le _ hi, extendZero_of_le _ hi]) e1)) h2

omit h hqM in
include hK in
/-- The moved points stay in the moved gaps. -/
theorem inGap_movedHead {x : Total 0 (M + k) l} {cx : ∀ i : Fin M, Fin (K (Fin.castAdd k i))}
    (hx : x ∈ σ.piece cx) (i : Fin M) :
    (movedIntervals σ c (Fin.castAdd k i)).InGap (cx i) x.2.2
      (movedHead q σ c (headTotal x) i) := by
  rw [movedIntervals_castAdd, movedHead, joinTotal_headTotal, centre_eq hx, mixFin, mix,
    extendZero_val]
  obtain ⟨t0, t1⟩ := moveTime_mem c x.2.2
  obtain ⟨hb, ha⟩ := hx.2 i
  set z := if (i : ℕ) < q then centreOf cx i
    else (squash ∘ squash) (extendZero M (headTotal x).1 ((i : ℕ) - q)) with hz
  have hzc : 4 * ((cx i : ℕ) : ℝ) - 1 < z ∧ z < 4 * ((cx i : ℕ) : ℝ) + 1 := by
    by_cases hi : (i : ℕ) < q
    · rw [hz, if_pos hi, centreOf, dif_pos i.2, Fin.eta]
      constructor <;> linarith
    · have h0 : (cx i : ℕ) = 0 := by
        have := hK i (not_lt.1 hi)
        omega
      obtain ⟨h1, h2⟩ := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1
        (squash_sq_lt_one (squash (extendZero M (headTotal x).1 ((i : ℕ) - q)))))
      rw [hz, if_neg hi, h0]
      simp only [Function.comp_apply, Nat.cast_zero, mul_zero]
      constructor <;> linarith
  set t := moveTime c x.2.2 with ht
  change (1 - t) * (σ.I (Fin.castAdd k i)).b (cx i).castSucc x.2.2 +
        t * (4 * (((cx i).castSucc : ℕ) : ℝ) - 1) <
      (1 - t) * x.2.1 (Fin.castAdd k i) + t * z ∧
    (1 - t) * x.2.1 (Fin.castAdd k i) + t * z <
      (1 - t) * (σ.I (Fin.castAdd k i)).a (cx i).succ x.2.2 +
        t * (4 * (((cx i).succ : ℕ) : ℝ) - 3)
  simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  rcases t0.eq_or_lt with h0 | h0
  · rw [← h0]
    constructor <;> linarith
  · constructor
    · nlinarith [mul_lt_mul_of_pos_left hzc.1 h0, mul_le_mul_of_nonneg_left hb.le (sub_nonneg.2 t1)]
    · nlinarith [mul_lt_mul_of_pos_left hzc.2 h0, mul_le_mul_of_nonneg_left ha.le (sub_nonneg.2 t1)]

include hK

/-- **The moved family of bordisms.** -/
noncomputable def movedBord : PBordSimplex 0 k (M + k) K l :=
  IsFamily.toTangBord (movedIntervals σ c)
    (M := (fun y : Total M k l => (movedHead q σ c y, y.2)) '' (headTotal '' σ.M))
    (by
      have hf : IsFamily k (fun j => σ.I (Fin.natAdd M j))
          ((fun y : Total M k l => (movedHead q σ c y, y.2)) '' (headTotal '' σ.M)) :=
        σ.isFamily_headTotal.image (movedHead q σ c)
          (fun y hy => by
            obtain ⟨G, h1, h2, h3, -⟩ := exists_movedHead_local h c hy
            exact ⟨G, h1, h2, h3⟩)
          (injOn_movedHead h c hqM)
      exact (funext (movedIntervals_natAdd σ c)).symm ▸ hf)
    (by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ i
      obtain ⟨cx, hcx, -⟩ := σ.existsUnique_piece hx
      exact ⟨cx i, inGap_movedHead c hK hcx i⟩)

/-- The point of the moved family under a point. -/
noncomputable def movedPoint (q : ℕ) (σ : TangSimplex 0 M k K l) (c : Fin (l + 1) → ℝ)
    (x : Total 0 (M + k) l) : Total 0 (M + k) l :=
  joinTotal (movedHead q σ c (headTotal x), (headTotal x).2)

/-- The points of the moved family are the moved points. -/
theorem movedBord_M : (movedBord h c hqM hK).M = movedPoint q σ c '' σ.M := by
  change joinTotal '' _ = _
  rw [Set.image_image, Set.image_image]
  rfl

omit hK in
/-- The moved points determine the points. -/
theorem injOn_movedPoint : Set.InjOn (movedPoint q σ c) σ.M := by
  intro x hx x' hx' he
  have e := congrArg headTotal he
  simp only [movedPoint, headTotal_joinTotal] at e
  have := injOn_movedHead h c hqM ⟨x, hx, rfl⟩ ⟨x', hx', rfl⟩ e
  rw [← joinTotal_headTotal x, this, joinTotal_headTotal]

/-- **The vertical planes of the moved family** are the images of the vertical planes under the
shifting derivative. -/
theorem verticalPlane_movedBord {x : Total 0 (M + k) l} (hx : x ∈ σ.M) :
    verticalPlane (movedBord h c hqM hK).M (movedPoint q σ c x) =
      (verticalPlane σ.M x).map (shiftLin M k q (moveTime c x.2.2)
        (fun j => deriv (squash ∘ squash) (extendZero M (headTotal x).1 j)) :
          EuclideanSpace ℝ (Fin 0 ⊕ Fin (M + k)) →ₗ[ℝ] _) := by
  set D := shiftLin M k q (moveTime c x.2.2)
    (fun j => deriv (squash ∘ squash) (extendZero M (headTotal x).1 j))
  have hy : headTotal x ∈ headTotal '' σ.M := ⟨x, hx, rfl⟩
  obtain ⟨G, hG, hGinj, heq, hGd⟩ := exists_movedHead_local h c hy
  obtain ⟨-, c', F, -, hF, -⟩ := σ.submersion x hx
  have hthin : ∀ w ∈ verticalPlane σ.M x, ∀ i : Fin M, M ≤ q + i →
      w (Sum.inr (Fin.castAdd k i)) = 0 := by
    intro w hw i hi
    obtain ⟨u, hu, rfl⟩ := hw
    have e : σ.complPath ⟨x, hx⟩ 0 (euclid 0 (M + k) u) = euclid 0 (M + k) u := by
      simp [TangSimplex.complPath, σ.framing_zero_apply hx hu]
    exact (congrArg (fun z : EuclideanSpace ℝ (Fin 0 ⊕ Fin (M + k)) =>
      z (Sum.inr (Fin.castAdd k i))) e).symm.trans (h.compl _ _ _ i hi)
  have himg : IsFamily k (fun j => σ.I (Fin.natAdd M j))
      ((fun y : Total M k l => ((movedHead q σ c y, y.2) : Total M k l)) '' (headTotal '' σ.M)) :=
    σ.isFamily_headTotal.image (movedHead q σ c)
      (fun z hz => by
        obtain ⟨G, h1, h2, h3, -⟩ := exists_movedHead_local h c hz
        exact ⟨G, h1, h2, h3⟩) (injOn_movedHead h c hqM)
  obtain ⟨-, c'', F'', -, hF'', -⟩ := himg.submersion _ ⟨_, hy, rfl⟩
  ext w
  rw [Submodule.mem_map, mem_verticalPlane_iff, movedBord_M]
  have hset : movedPoint q σ c '' σ.M = joinTotal ''
      ((fun y : Total M k l => ((movedHead q σ c y, y.2) : Total M k l)) ''
        (headTotal '' σ.M)) := by
    rw [Set.image_image, Set.image_image]
    rfl
  have hmem : ((movedHead q σ c (headTotal x), (headTotal x).2) : Total M k l) ∈
      (fun y : Total M k l => ((movedHead q σ c y, y.2) : Total M k l)) '' (headTotal '' σ.M) :=
    ⟨_, hy, rfl⟩
  rw [hset, movedPoint, mem_verticalSpace_joinTotal _ hmem hF'',
    σ.isFamily_headTotal.verticalSpace_image
      (movedHead q σ c) (fun z hz => by
        obtain ⟨G, h1, h2, h3, -⟩ := exists_movedHead_local h c hz
        exact ⟨G, h1, h2, h3⟩) (injOn_movedHead h c hqM) hy hG hGinj heq]
  constructor
  · rintro ⟨v, hv, h3, h4⟩
    rw [mem_verticalSpace_headTotal σ.M hx hF] at hv
    refine ⟨euclid 0 (M + k) (0, Fin.addCases v.1 v.2), ⟨_, hv, rfl⟩, ?_⟩
    have hu : ∀ i : Fin M, M ≤ q + i → v.1 i = 0 := fun i hi =>
      (Fin.addCases_left (motive := fun _ => ℝ) (left := v.1) (right := v.2) i).symm.trans
        (hthin _ ⟨_, hv, rfl⟩ i hi)
    ext a
    rcases a with a | a
    · exact a.elim0
    induction a using Fin.addCases with
    | left i => exact (hGd v.1 v.2 hu i).symm.trans (congrFun h3 i)
    | right j =>
      exact ((shiftLin_natAdd _ j).trans (euclid_addCases_natAdd v.1 v.2 j)).trans (congrFun h4 j)
  · rintro ⟨w', hw', rfl⟩
    let v : (Fin M → ℝ) × (Fin k → ℝ) :=
      (fun i => w' (Sum.inr (Fin.castAdd k i)), fun j => w' (Sum.inr (Fin.natAdd M j)))
    have hv' : euclid 0 (M + k) (0, (Fin.addCases v.1 v.2 : Fin (M + k) → ℝ)) = w' := by
      ext a
      rcases a with a | a
      · exact a.elim0
      induction a using Fin.addCases with
      | left i => exact euclid_addCases_castAdd v.1 v.2 i
      | right j => exact euclid_addCases_natAdd v.1 v.2 j
    refine ⟨v, ?_, funext fun i => ?_, funext fun j => ?_⟩
    · rw [mem_verticalSpace_headTotal σ.M hx hF]
      have := hw'
      rw [← hv', mem_verticalPlane_iff, ContinuousLinearEquiv.symm_apply_apply] at this
      exact this
    · refine (hGd v.1 v.2 (hthin w' hw') i).trans ?_
      rw [hv']
      rfl
    · exact (shiftLin_natAdd w' j).symm

end HigherTangle.Bridge
