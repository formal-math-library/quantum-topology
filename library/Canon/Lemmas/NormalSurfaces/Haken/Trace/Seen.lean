/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Haken.Trace.Parity
import Canon.Lemmas.NormalSurfaces.Haken.Trace.State

/-!
# The zeros of a face seen by a crossing

A crossing sees the zeros of its face that are limits both of the positive region of its coloured
point and of the negative region of its uncoloured point.  This is constant near each zero, only
the two ends of an arc see the same zeros, and a locally constant function of the zeros of a
face takes one value on the zeros seen by one crossing.

* `NormalSurfaces.Haken.Sees`: seeing.
* `NormalSurfaces.Haken.sees_endFlip_iff`: the two ends of an arc see alike.
* `NormalSurfaces.Haken.apply_eq_of_sees`: locally constant functions on seen zeros.

This file contains lemmas and auxiliary definitions only.
-/

open Filter Set Topology TetrahedralGluing

namespace NormalSurfaces.Haken

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {f : g.space → ℝ}
  (hf : IsInGeneralPosition g f) (hN : IsFine g f N)

/-- A convex set of the tetrahedron joins its points. -/
theorem joinedIn_of_convex {S : Set (Fin 4 → ℝ)} (hS : Convex ℝ S)
    {T : Set (stdSimplex ℝ (Fin 4))} {u v : stdSimplex ℝ (Fin 4)} (hu : (u : Fin 4 → ℝ) ∈ S)
    (hv : (v : Fin 4 → ℝ) ∈ S)
    (hT : ∀ w : stdSimplex ℝ (Fin 4), (w : Fin 4 → ℝ) ∈ S → w ∈ T) : JoinedIn T u v := by
  obtain ⟨γ, hγ⟩ := (((convex_stdSimplex ℝ (Fin 4)).inter hS).isPathConnected
    ⟨(u : Fin 4 → ℝ), u.2, hu⟩).joinedIn (u : Fin 4 → ℝ) ⟨u.2, hu⟩ v ⟨v.2, hv⟩
  exact ⟨{ toFun := fun i => ⟨γ i, (hγ i).1⟩
           continuous_toFun := γ.continuous.subtype_mk _
           source' := Subtype.ext γ.source
           target' := Subtype.ext γ.target }, fun i => hT _ (hγ i).2⟩

include hf in
/-- On a face no clopen part of the zeros can be got round. -/
theorem false_of_joinedIn_avoiding {φ : τ × Fin 4} {P : stdSimplex ℝ (Fin 4) → Prop}
    (hP : ∀ x ∈ faceSide f φ {0}, ∀ᶠ y in 𝓝 x, y ∈ faceSide f φ {0} → (P y ↔ P x))
    {z : stdSimplex ℝ (Fin 4)} (hz : z ∈ faceSide f φ {0}) (hPz : P z)
    (hjoin : ∀ V ∈ 𝓝 z, ∃ p ∈ V, ∃ q ∈ V, p ∈ faceSide f φ (Ioi 0) ∧ q ∈ faceSide f φ (Iio 0) ∧
      JoinedIn {y : stdSimplex ℝ (Fin 4) |
        (y : Fin 4 → ℝ) φ.2 = 0 ∧ ¬ (readTetrahedron f φ.1 y = 0 ∧ P y)} p q) :
    False := by
  let S : Set (Fin 4 → ℝ) := stdSimplex ℝ (Fin 4) ∩ {w | w φ.2 = 0}
  have hS : Convex ℝ S :=
    (convex_stdSimplex ℝ _).inter (convex_hyperplane (LinearMap.proj φ.2).isLinear _)
  have := hS.contractibleSpace ⟨(z : Fin 4 → ℝ), z.2, hz.1⟩
  have := hS.locallyPathConnectedSpace
  let ι : S → stdSimplex ℝ (Fin 4) := fun w => ⟨w.1, w.2.1⟩
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  refine false_of_path_avoiding_zeros (X := S) (h := fun w => readTetrahedron f φ.1 (ι w))
    ((hf.continuous_read φ.1).comp hι) (P := fun w => P (ι w))
    (fun x hx => (hι.continuousAt.eventually (hP (ι x) ⟨x.2.2, hx⟩)).mono
      fun y hy hy0 => hy ⟨y.2.2, hy0⟩) (z := ⟨(z : Fin 4 → ℝ), z.2, hz.1⟩) hz.2 hPz ?_
  intro V hV
  obtain ⟨U, hU, hUV⟩ := (mem_nhds_subtype S _ V).1 hV
  obtain ⟨p, hp, q, hq, hpp, hqq, γ, hγ⟩ :=
    hjoin _ (continuous_subtype_val.continuousAt.preimage_mem_nhds hU)
  exact ⟨⟨(p : Fin 4 → ℝ), p.2, hpp.1⟩, hUV hp, ⟨(q : Fin 4 → ℝ), q.2, hqq.1⟩, hUV hq,
    hpp.2, hqq.2, { toFun := fun i => (⟨(γ i : Fin 4 → ℝ), (γ i).2, (hγ i).1⟩ : S)
                    continuous_toFun :=
                      (continuous_subtype_val.comp γ.continuous).subtype_mk _
                    source' := Subtype.ext
                      (congrArg (fun w : stdSimplex ℝ (Fin 4) => (w : Fin 4 → ℝ)) γ.source)
                    target' := Subtype.ext
                      (congrArg (fun w : stdSimplex ℝ (Fin 4) => (w : Fin 4 → ℝ)) γ.target) },
    fun i => (hγ i).2⟩

/-- The part of one sign of a face that is joined to a point of the grid. -/
def region (f : g.space → ℝ) (φ : τ × Fin 4) (A : Set ℝ) (p : Point N) :
    Set (stdSimplex ℝ (Fin 4)) :=
  {w | JoinedIn (faceSide f φ A) (gridPlace p) w}

/-- A point of the tetrahedra is seen by a crossing. -/
def Sees (φ : (traceState hf hN).Crossing) (a : Σ _ : τ, stdSimplex ℝ (Fin 4)) : Prop :=
  a.1 = φ.tetrahedron ∧ a.2 ∈ closure (region f (φ.tetrahedron, φ.face) (Ioi 0) φ.near) ∧
    a.2 ∈ closure (region f (φ.tetrahedron, φ.face) (Iio 0) φ.far)

/-- A crossing sees its own zero. -/
theorem sees_crossingPlace (φ : (traceState hf hN).Crossing) :
    Sees hf hN φ ⟨φ.tetrahedron, crossingPlace hf hN φ⟩ :=
  ⟨rfl, crossingPlace_mem_closure_pos hf hN φ, crossingPlace_mem_closure_neg hf hN φ⟩

variable {hf hN}

/-- A seen point is a zero of the face. -/
theorem Sees.mem_zero {φ : (traceState hf hN).Crossing} {a : Σ _ : τ, stdSimplex ℝ (Fin 4)}
    (h : Sees hf hN φ a) : a.2 ∈ faceSide f (φ.tetrahedron, φ.face) {0} := by
  obtain ⟨-, h1, h2⟩ := h
  have hc := hf.continuous_read φ.tetrahedron
  have hface : IsClosed {w : stdSimplex ℝ (Fin 4) | (w : Fin 4 → ℝ) φ.face = 0} :=
    isClosed_eq ((continuous_apply _).comp continuous_subtype_val) continuous_const
  refine ⟨(closure_minimal (fun w hw => hw.target_mem.1) hface) h1, le_antisymm ?_ ?_⟩
  · exact (closure_minimal (fun w hw => (hw.target_mem.2 : _ < (0 : ℝ)).le)
      (isClosed_le hc continuous_const)) h2
  · exact (closure_minimal (fun w hw => (hw.target_mem.2 : (0 : ℝ) < _).le)
      (isClosed_le continuous_const hc)) h1

/-- Joined points have one region. -/
theorem region_eq {φ : τ × Fin 4} {A : Set ℝ} {p q : Point N}
    (h : JoinedIn (faceSide f φ A) (gridPlace p) (gridPlace q)) :
    region f φ A p = region f φ A q :=
  ext fun _ => ⟨fun e => h.symm.trans e, fun e => h.trans e⟩

/-- Near a zero of a face the regions that come close to it are the same. -/
theorem mem_closure_region_of_near {φ : τ × Fin 4} {A : Set ℝ} {p : Point N}
    {V : Set (stdSimplex ℝ (Fin 4))}
    (hV : ∀ u ∈ V ∩ faceSide f φ A, ∀ v ∈ V ∩ faceSide f φ A, JoinedIn (faceSide f φ A) u v)
    {z z' : stdSimplex ℝ (Fin 4)} (hz : z ∈ interior V) (hz' : z' ∈ interior V)
    (hz'c : z' ∈ closure (faceSide f φ A)) (h : z ∈ closure (region f φ A p)) :
    z' ∈ closure (region f φ A p) := by
  obtain ⟨w, hwV, hw⟩ := mem_closure_iff.1 h _ isOpen_interior hz
  refine closure_mono ?_ (isOpen_interior.inter_closure ⟨hz', hz'c⟩)
  exact fun v hv => (hw : JoinedIn _ _ _).trans
    (hV w ⟨interior_subset hwV, (hw : JoinedIn _ _ _).target_mem⟩ v ⟨interior_subset hv.1, hv.2⟩)

/-- **Being seen is constant near a zero of a face.** -/
theorem eventually_sees_iff {t : τ} {c : Fin 4} {z : stdSimplex ℝ (Fin 4)}
    (hz : z ∈ faceSide f (t, c) {0}) :
    ∀ᶠ z' in 𝓝 z, z' ∈ faceSide f (t, c) {0} → ∀ φ : (traceState hf hN).Crossing,
      φ.tetrahedron = t → φ.face = c → (Sees hf hN φ ⟨t, z'⟩ ↔ Sees hf hN φ ⟨t, z⟩) := by
  obtain ⟨V, hV, hp, hn, hzp, hzn⟩ := hf.face (t, c) z hz
  obtain ⟨W, hW, -⟩ : ∃ W ∈ 𝓝 z, W ⊆ V := ⟨V, hV, Subset.rfl⟩
  filter_upwards [interior_mem_nhds.2 hV] with z' hz' hz'0 φ ht hc
  obtain ⟨-, -, -, -, hz'p, hz'n⟩ := hf.face (t, c) z' hz'0
  have hzi : z ∈ interior V := mem_interior_iff_mem_nhds.2 hV
  subst ht hc
  exact ⟨fun h => ⟨rfl, mem_closure_region_of_near hp hz' hzi hzp h.2.1,
      mem_closure_region_of_near hn hz' hzi hzn h.2.2⟩,
    fun h => ⟨rfl, mem_closure_region_of_near hp hzi hz' hz'p h.2.1,
      mem_closure_region_of_near hn hzi hz' hz'n h.2.2⟩⟩

/-- Two crossings of one face that see one zero have the same regions. -/
theorem Sees.joinedIn {φ ψ : (traceState hf hN).Crossing} {a : Σ _ : τ, stdSimplex ℝ (Fin 4)}
    (h : Sees hf hN φ a) (h' : Sees hf hN ψ a) (hc : ψ.face = φ.face) :
    JoinedIn (faceSide f (φ.tetrahedron, φ.face) (Ioi 0)) (gridPlace φ.near) (gridPlace ψ.near) ∧
      JoinedIn (faceSide f (φ.tetrahedron, φ.face) (Iio 0)) (gridPlace φ.far)
        (gridPlace ψ.far) := by
  obtain ⟨V, hV, hp, hn, -, -⟩ := hf.face _ a.2 h.mem_zero
  have ht : ψ.tetrahedron = φ.tetrahedron := h'.1.symm.trans h.1
  have key : ∀ (A : Set ℝ) (p q : Point N),
      (∀ u ∈ V ∩ faceSide f (φ.tetrahedron, φ.face) A,
        ∀ v ∈ V ∩ faceSide f (φ.tetrahedron, φ.face) A,
          JoinedIn (faceSide f (φ.tetrahedron, φ.face) A) u v) →
      a.2 ∈ closure (region f (φ.tetrahedron, φ.face) A p) →
      a.2 ∈ closure (region f (φ.tetrahedron, φ.face) A q) →
      JoinedIn (faceSide f (φ.tetrahedron, φ.face) A) (gridPlace p) (gridPlace q) := by
    intro A p q hV' h1 h2
    obtain ⟨u, huV, hu⟩ := mem_closure_iff_nhds.1 h1 V hV
    obtain ⟨v, hvV, hv⟩ := mem_closure_iff_nhds.1 h2 V hV
    exact (hu : JoinedIn _ _ _).trans ((hV' u ⟨huV, (hu : JoinedIn _ _ _).target_mem⟩ v
      ⟨hvV, (hv : JoinedIn _ _ _).target_mem⟩).trans (hv : JoinedIn _ _ _).symm)
  exact ⟨key _ _ _ hp h.2.1 (by simpa only [ht, hc] using h'.2.1),
    key _ _ _ hn h.2.2 (by simpa only [ht, hc] using h'.2.2)⟩

/-- Crossings of one face that see one zero are the ends of one arc. -/
theorem Sees.eq_or_eq_endFlip {φ ψ : (traceState hf hN).Crossing}
    {a : Σ _ : τ, stdSimplex ℝ (Fin 4)} (h : Sees hf hN φ a) (h' : Sees hf hN ψ a)
    (hc : ψ.face = φ.face) : ψ = φ ∨ ψ = φ.endFlip := by
  refine or_iff_not_imp_left.2 fun hne => (State.Crossing.IsOtherEnd.endFlip_eq ?_).symm
  obtain ⟨h1, h2⟩ := h.joinedIn h' hc
  exact ⟨hne, h'.1.symm.trans h.1, hc, ⟨φ.onFace_near, hc ▸ ψ.onFace_near, h1⟩,
    dualRel_of_joinedIn hf hN φ.onFace_far (hc ▸ ψ.onFace_far) h2⟩

variable (hf hN)

/-- **The uncoloured ends of an arc are joined in the negative part of the face.** -/
theorem joinedIn_far_endFlip (φ : (traceState hf hN).Crossing) :
    JoinedIn (faceSide f (φ.tetrahedron, φ.face) (Iio 0)) (gridPlace φ.far)
      (gridPlace φ.endFlip.far) := by
  by_contra hne
  obtain ⟨x, y, hxy, h0, hx, hy⟩ := φ.adj
  obtain ⟨hu, hu0, hpos, hneg⟩ := crossingParam_spec hf hN φ
  set u := crossingParam hf hN φ with hudef
  have hcx : φ.face ≠ x := fun e => by
    have h1 : φ.near.1 φ.face = 0 := φ.onFace_near
    rw [e] at h1
    omega
  have hcy : φ.face ≠ y := fun e => by
    have h1 : φ.far.1 φ.face = 0 := φ.onFace_far
    rw [e] at h1
    omega
  have key : ∀ c x y : Fin 4, x ≠ y → c ≠ x → c ≠ y → ∃ b, b ≠ c ∧ b ≠ x ∧ b ≠ y := by decide
  obtain ⟨b, hbc, hbx, hby⟩ := key φ.face x y hxy hcx hcy
  let P : stdSimplex ℝ (Fin 4) → Prop := fun w => Sees hf hN φ ⟨φ.tetrahedron, w⟩
  set z := crossingPlace hf hN φ with hzdef
  -- the only seen zero on the rim is that of the crossing
  have hrim : ∀ w : stdSimplex ℝ (Fin 4), (w : Fin 4 → ℝ) φ.face = 0 →
      (∃ d, d ≠ φ.face ∧ (w : Fin 4 → ℝ) d = 0) → w ≠ z →
      w ∈ {w : stdSimplex ℝ (Fin 4) | (w : Fin 4 → ℝ) φ.face = 0 ∧
        ¬ (readTetrahedron f φ.tetrahedron w = 0 ∧ P w)} := by
    rintro w hw ⟨d, hd, hwd⟩ hwz
    refine ⟨hw, ?_⟩
    rintro ⟨hw0, hP⟩
    obtain ⟨ψ, ht, hψc, hψw⟩ := exists_crossingPlace_eq hf hN hd.symm hw hwd hw0
    have hs : Sees hf hN ψ ⟨φ.tetrahedron, w⟩ := by
      have := sees_crossingPlace hf hN ψ
      rwa [hψw, ht] at this
    obtain ⟨h1, h2⟩ := Sees.joinedIn hP hs hψc
    rcases Sees.eq_or_eq_endFlip hP hs hψc with rfl | rfl
    · exact hwz hψw.symm
    · exact hne h2
  have hzy : (0 : ℝ) < (z : Fin 4 → ℝ) y := lt_of_le_of_ne (z.2.1 y) fun e => by
    obtain ⟨-, e'⟩ := (crossingPlace_eq_zero_iff hf hN φ y).1 e.symm
    omega
  have hzx : (0 : ℝ) < (z : Fin 4 → ℝ) x := lt_of_le_of_ne (z.2.1 x) fun e => by
    obtain ⟨e', -⟩ := (crossingPlace_eq_zero_iff hf hN φ x).1 e.symm
    omega
  refine false_of_joinedIn_avoiding hf (φ := (φ.tetrahedron, φ.face)) (P := P)
    (fun w hw => (eventually_sees_iff hw).mono fun w' hw' hw'0 => hw' hw'0 φ rfl rfl)
    (z := z) ⟨crossingPlace_face hf hN φ, hu0⟩ (sees_crossingPlace hf hN φ) fun V hV => ?_
  have hmem : (stepPlace φ.near φ.far) ⁻¹' V ∈ 𝓝 u :=
    (continuous_stepPlace _ _).continuousAt.preimage_mem_nhds hV
  obtain ⟨v, hvV, hv⟩ := (((Filter.Eventually.filter_mono nhdsWithin_le_nhds hmem :
    ∀ᶠ v in 𝓝[<] u, stepPlace φ.near φ.far v ∈ V)).and (Ioo_mem_nhdsLT hu.1)).exists
  obtain ⟨v', hvV', hv'⟩ := (((Filter.Eventually.filter_mono nhdsWithin_le_nhds hmem :
    ∀ᶠ v in 𝓝[>] u, stepPlace φ.near φ.far v ∈ V)).and (Ioo_mem_nhdsGT hu.2)).exists
  have hface : ∀ w, (stepPlace φ.near φ.far w : Fin 4 → ℝ) φ.face = 0 :=
    fun w => stepPlace_onFace φ.onFace_near φ.onFace_far w
  have hb : ∀ w, (stepPlace φ.near φ.far w : Fin 4 → ℝ) b = 0 :=
    fun w => stepPlace_onFace (a := b) (h0 b hbx hby).1 (h0 b hbx hby).2 w
  have hvI : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1.le, hv.2.le.trans hu.2.le⟩
  have hvI' : v' ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le.trans hv'.1.le, hv'.2.le⟩
  have hyR : (φ.near.1 y : ℝ) + 1 = φ.far.1 y := by exact_mod_cast hy
  have hxR : (φ.far.1 x : ℝ) + 1 = φ.near.1 x := by exact_mod_cast hx
  have hpy : (stepPlace φ.near φ.far v : Fin 4 → ℝ) y < (z : Fin 4 → ℝ) y := by
    rw [hzdef, crossingPlace, stepPlace_apply _ _ hvI,
      stepPlace_apply _ _ (Ioo_subset_Icc_self hu), ← hyR]
    rw [div_lt_div_iff_of_pos_right (by positivity)]
    nlinarith [hv.2]
  have hqx : (stepPlace φ.near φ.far v' : Fin 4 → ℝ) x < (z : Fin 4 → ℝ) x := by
    rw [hzdef, crossingPlace, stepPlace_apply _ _ hvI',
      stepPlace_apply _ _ (Ioo_subset_Icc_self hu), ← hxR]
    rw [div_lt_div_iff_of_pos_right (by positivity)]
    nlinarith [hv'.1]
  let cor : Fin 4 → stdSimplex ℝ (Fin 4) := fun d => ⟨Pi.single d 1, single_mem_stdSimplex ℝ d⟩
  have hcor : ∀ d e, d ≠ e → (cor d : Fin 4 → ℝ) e = 0 := fun d e h => Pi.single_eq_of_ne h.symm _
  refine ⟨_, hvV, _, hvV', ⟨hface _, hpos _ ⟨hv.1.le, hv.2⟩⟩,
    ⟨hface _, hneg _ ⟨hv'.1, hv'.2.le⟩⟩, ?_⟩
  have hpl : ∀ d, Convex ℝ {w : Fin 4 → ℝ | w d = 0} :=
    fun d => convex_hyperplane (LinearMap.proj d).isLinear _
  refine (joinedIn_of_convex (S := {w | w φ.face = 0} ∩ ({w | w b = 0} ∩
      {w | w y < (z : Fin 4 → ℝ) y})) ((hpl _).inter ((hpl _).inter
        (convex_halfSpace_lt (LinearMap.proj y).isLinear _))) (u := stepPlace φ.near φ.far v)
      (v := cor x) ⟨hface _, hb _, hpy⟩
      ⟨hcor x _ hcx.symm, hcor x b hbx.symm, lt_of_eq_of_lt (hcor x y hxy) hzy⟩
      fun w hw => hrim w hw.1 ⟨b, hbc, hw.2.1⟩
        fun e => (show (w : Fin 4 → ℝ) y < _ from hw.2.2).ne (by rw [e])).trans
    ((joinedIn_of_convex (S := {w | w φ.face = 0} ∩ {w | w y = 0}) ((hpl _).inter (hpl _))
      (u := cor x) (v := cor b) ⟨hcor x _ hcx.symm, hcor x y hxy⟩ ⟨hcor b _ hbc, hcor b y hby⟩
      fun w hw => hrim w hw.1 ⟨y, hcy.symm, hw.2⟩ fun e => hzy.ne' (e ▸ hw.2)).trans
    ((joinedIn_of_convex (S := {w | w φ.face = 0} ∩ {w | w x = 0}) ((hpl _).inter (hpl _))
      (u := cor b) (v := cor y) ⟨hcor b _ hbc, hcor b x hbx⟩
      ⟨hcor y _ hcy.symm, hcor y x hxy.symm⟩
      fun w hw => hrim w hw.1 ⟨x, hcx.symm, hw.2⟩ fun e => hzx.ne' (e ▸ hw.2)).trans
    (joinedIn_of_convex (S := {w | w φ.face = 0} ∩ ({w | w b = 0} ∩
      {w | w x < (z : Fin 4 → ℝ) x})) ((hpl _).inter ((hpl _).inter
        (convex_halfSpace_lt (LinearMap.proj x).isLinear _))) (u := cor y)
      (v := stepPlace φ.near φ.far v')
      ⟨hcor y _ hcy.symm, hcor y b hby.symm, lt_of_eq_of_lt (hcor y x hxy.symm) hzx⟩
      ⟨hface _, hb _, hqx⟩
      fun w hw => hrim w hw.1 ⟨b, hbc, hw.2.1⟩
        fun e => (show (w : Fin 4 → ℝ) x < _ from hw.2.2).ne (by rw [e]))))

/-- **The two ends of an arc see the same zeros.** -/
theorem sees_endFlip_iff (φ : (traceState hf hN).Crossing)
    (a : Σ _ : τ, stdSimplex ℝ (Fin 4)) : Sees hf hN φ.endFlip a ↔ Sees hf hN φ a := by
  obtain ⟨-, ht, hc, hrel, -⟩ := φ.isOtherEnd_endFlip
  unfold Sees
  rw [ht, hc, region_eq hrel.2.2, region_eq (joinedIn_far_endFlip hf hN φ)]

variable {hf hN}

/-- Changing the tetrahedron carries seen zeros to seen zeros. -/
theorem Sees.sheetFlip {φ : (traceState hf hN).Crossing} {z : stdSimplex ℝ (Fin 4)}
    (h : Sees hf hN φ ⟨φ.tetrahedron, z⟩) :
    Sees hf hN φ.sheetFlip (gluedPoint g (φ.tetrahedron, φ.face) z) :=
  ⟨rfl, map_mem_closure (f := relabelPoint (g.vertexMap (φ.tetrahedron, φ.face))⁻¹)
      (continuous_relabelPoint _) h.2.1 fun _ hw => JoinedIn.faceSide_partner hw,
    map_mem_closure (f := relabelPoint (g.vertexMap (φ.tetrahedron, φ.face))⁻¹)
      (continuous_relabelPoint _) h.2.2 fun _ hw => JoinedIn.faceSide_partner hw⟩

/-- **A locally constant function of the zeros of a face is constant on the seen ones.** -/
theorem apply_eq_of_sees {X : Sort*} {φ : (traceState hf hN).Crossing}
    {A : stdSimplex ℝ (Fin 4) → X}
    (hA : ∀ z ∈ faceSide f (φ.tetrahedron, φ.face) {0}, ∀ᶠ w in 𝓝 z,
      w ∈ faceSide f (φ.tetrahedron, φ.face) {0} → A w = A z)
    {z w : stdSimplex ℝ (Fin 4)} (hz : Sees hf hN φ ⟨φ.tetrahedron, z⟩)
    (hw : Sees hf hN φ ⟨φ.tetrahedron, w⟩) : A z = A w := by
  by_contra hne
  refine false_of_joinedIn_avoiding hf (φ := (φ.tetrahedron, φ.face)) (P := fun v => A v = A z)
    (fun v hv => (hA v hv).mono fun v' h h' => by rw [h h']) hz.mem_zero rfl fun V hV => ?_
  obtain ⟨p, hpV, hp⟩ := mem_closure_iff_nhds.1 hz.2.1 V hV
  obtain ⟨q, hqV, hq⟩ := mem_closure_iff_nhds.1 hz.2.2 V hV
  have hoff : ∀ v : stdSimplex ℝ (Fin 4), (v : Fin 4 → ℝ) φ.face = 0 →
      readTetrahedron f φ.tetrahedron v ≠ 0 →
      v ∈ {y : stdSimplex ℝ (Fin 4) | (y : Fin 4 → ℝ) φ.face = 0 ∧
        ¬ (readTetrahedron f φ.tetrahedron y = 0 ∧ A y = A z)} :=
    fun v hv h => ⟨hv, fun e => h e.1⟩
  obtain ⟨W, hW, hWf⟩ := Filter.eventually_iff_exists_mem.1 (hA w hw.mem_zero)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hW
  obtain ⟨p', hp'r, hp'⟩ := mem_closure_iff_nhds.1 hw.2.1 _ (Metric.ball_mem_nhds w hr)
  obtain ⟨q', hq'r, hq'⟩ := mem_closure_iff_nhds.1 hw.2.2 _ (Metric.ball_mem_nhds w hr)
  refine ⟨p, hpV, q, hqV, (hp : JoinedIn _ _ _).target_mem, (hq : JoinedIn _ _ _).target_mem, ?_⟩
  refine (((hp : JoinedIn _ _ _).symm.trans hp').mono fun v hv => hoff v hv.1 hv.2.ne').trans ?_
  refine JoinedIn.trans ?_
    (((hq' : JoinedIn _ _ _).symm.trans hq).mono fun v hv => hoff v hv.1 hv.2.ne)
  refine joinedIn_of_convex (S := {v : Fin 4 → ℝ | v φ.face = 0} ∩
      Metric.ball (w : Fin 4 → ℝ) r)
    ((convex_hyperplane (LinearMap.proj φ.face).isLinear _).inter (convex_ball _ _))
    ⟨(hp' : JoinedIn _ _ _).target_mem.1, hp'r⟩ ⟨(hq' : JoinedIn _ _ _).target_mem.1, hq'r⟩
    fun v hv => ⟨hv.1, fun e => hne ?_⟩
  rw [← e.2, hWf v (hball hv.2) ⟨hv.1, e.1⟩]

end NormalSurfaces.Haken
