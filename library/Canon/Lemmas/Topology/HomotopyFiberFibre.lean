/-
The homotopy groups of the fibres of a homotopy fibre.
-/
import Canon.Lemmas.HomotopyGroup.BasepointChange
import Canon.Lemmas.Topology.VerticalPath
import Canon.Topology.Category.CompactlyGenerated.Equivariant

/-!
# The fibres of a homotopy fibre over the source

The homotopy fibre of `f : X → Y` over `y₀` projects to `X`.  Its fibre over `x` is the space of the
paths from `y₀` to `f x`.  A map of the boundary of a cube to this fibre sweeps out a map of the
boundary of a cube of one more dimension to `Y`, which is constant on the first two faces.  If the
second map extends to the cube, then so does the first.  So the `n`-th homotopy groups of the fibre
are trivial if the `(n + 1)`-st of `Y` are.

## Main definitions and results

* `FibrewiseMap.sweep`: the map to `Y`.
* `FibrewiseMap.exists_extension_of_sweep`: the extension of the map to the fibre.
* `FibrewiseMap.face`: a generalized loop as a map of the boundary of a cube.
* `FibrewiseMap.exists_homotopic_face`: every map of the boundary is homotopic to such a map.
* `FibrewiseMap.subsingleton_homotopyFiberOver`: the homotopy groups.
-/

open Topology Topology.Homotopy unitInterval DeltaGeneratedQuillen

noncomputable section

namespace FibrewiseMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)} {y₀ : Y} {m : ℕ}

open Classical in
/-- The point at the time `w 0` on the path of the point `cubeTail w` of the boundary, or the common
start or end of the paths. -/
def sweepFun (x : X) (a : Cube.boundary (Fin m) → f.HomotopyFiberOver y₀)
    (w : I^(Fin (m + 1))) : Y :=
  if h : cubeTail w ∈ Cube.boundary (Fin m) then (a ⟨_, h⟩).1.1 (w 0) else
    if w 0 = 0 then y₀ else f x

section

variable {x : X} {a : Cube.boundary (Fin m) → f.HomotopyFiberOver y₀} {w : I^(Fin (m + 1))}

theorem sweepFun_of_mem (h : cubeTail w ∈ Cube.boundary (Fin m)) :
    sweepFun x a w = (a ⟨_, h⟩).1.1 (w 0) :=
  dif_pos h

theorem sweepFun_zero (hw : w 0 = 0) : sweepFun x a w = y₀ := by
  by_cases h : cubeTail w ∈ Cube.boundary (Fin m)
  · rw [sweepFun_of_mem h, hw]
    exact (a _).2.1
  · exact (dif_neg h).trans (if_pos hw)

theorem sweepFun_one (ha : ∀ s, (a s).1.2 = x) (hw : w 0 = 1) : sweepFun x a w = f x := by
  by_cases h : cubeTail w ∈ Cube.boundary (Fin m)
  · rw [sweepFun_of_mem h, hw, ← ha ⟨_, h⟩]
    exact (a _).2.2
  · exact (dif_neg h).trans (if_neg (by rw [hw]; exact one_ne_zero))

end

/-- A family of maps to the fibres sweeps out a continuous family of maps. -/
theorem continuous_sweepFun {Z : Type*} [TopologicalSpace Z] {β : Z → X} (hβ : Continuous β)
    (A : C(Z × Cube.boundary (Fin m), f.HomotopyFiberOver y₀)) (hA : ∀ z s, (A (z, s)).1.2 = β z) :
    Continuous fun p : Z × Cube.boundary (Fin (m + 1)) =>
      sweepFun (β p.1) (fun s => A (p.1, s)) p.2.1 := by
  have hw : Continuous fun p : Z × Cube.boundary (Fin (m + 1)) => p.2.1 :=
    continuous_subtype_val.comp continuous_snd
  have hw0 : Continuous fun p : Z × Cube.boundary (Fin (m + 1)) => p.2.1 0 :=
    (continuous_apply 0).comp hw
  have h0 : IsClosed {p : Z × Cube.boundary (Fin (m + 1)) | p.2.1 0 = 0} :=
    isClosed_eq hw0 continuous_const
  have h1 : IsClosed {p : Z × Cube.boundary (Fin (m + 1)) | p.2.1 0 = 1} :=
    isClosed_eq hw0 continuous_const
  have h2 : IsClosed {p : Z × Cube.boundary (Fin (m + 1)) |
      cubeTail p.2.1 ∈ Cube.boundary (Fin m)} :=
    (isClosed_boundary m).preimage ((continuous_cubeTail m).comp hw)
  rw [← continuousOn_univ]
  refine ContinuousOn.mono (ContinuousOn.union_of_isClosed ?_
    (ContinuousOn.union_of_isClosed ?_ ?_ h1 h2) h0 (h1.union h2)) fun p _ => ?_
  · exact continuous_const.continuousOn.congr fun p hp => sweepFun_zero hp
  · exact (f.continuous.comp (hβ.comp continuous_fst)).continuousOn.congr
      fun p hp => sweepFun_one (hA p.1) hp
  · rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun p : {p : Z × Cube.boundary (Fin (m + 1)) |
        cubeTail p.2.1 ∈ Cube.boundary (Fin m)} =>
        (A (p.1.1, ⟨cubeTail p.1.2.1, p.2⟩)).1.1 (p.1.2.1 0) :=
      (continuous_fst.comp (continuous_subtype_val.comp (A.continuous.comp
        ((continuous_fst.comp continuous_subtype_val).prodMk
          (((continuous_cubeTail m).comp (hw.comp continuous_subtype_val)).subtype_mk _))))).eval
            (hw0.comp continuous_subtype_val)
    exact hc.congr fun p => (sweepFun_of_mem (a := fun s => A (p.1.1, s)) p.2).symm
  · rcases (mem_boundary_succ_iff p.2.1).1 p.2.2 with (h | h) | h
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)]

variable {x : X}

/-- The map that a map of the boundary of a cube to a fibre sweeps out. -/
def sweep (a : C(Cube.boundary (Fin m), {z : f.HomotopyFiberOver y₀ // z.1.2 = x})) :
    C(Cube.boundary (Fin (m + 1)), Y) :=
  ⟨fun w => sweepFun x (fun s => (a s).1) w, (continuous_sweepFun (Z := Unit) (β := fun _ => x)
    continuous_const ⟨fun p => (a p.2).1, by fun_prop⟩ fun _ s => (a s).2).comp
      (.prodMk_right ())⟩

section

variable {a : C(Cube.boundary (Fin m), {z : f.HomotopyFiberOver y₀ // z.1.2 = x})}
  {w : Cube.boundary (Fin (m + 1))}

theorem sweep_of_mem (h : cubeTail w.1 ∈ Cube.boundary (Fin m)) :
    sweep a w = (a ⟨_, h⟩).1.1.1 (w.1 0) :=
  sweepFun_of_mem (a := fun s => (a s).1) h

theorem sweep_zero (h : w.1 0 = 0) : sweep a w = y₀ :=
  sweepFun_zero (x := x) (a := fun s => (a s).1) h

theorem sweep_one (h : w.1 0 = 1) : sweep a w = f x :=
  sweepFun_one (fun s => (a s).2) h

end

/-- The maps that homotopic maps sweep out are homotopic. -/
theorem homotopic_sweep
    {a a' : C(Cube.boundary (Fin m), {z : f.HomotopyFiberOver y₀ // z.1.2 = x})}
    (h : a.Homotopic a') : (sweep a).Homotopic (sweep a') := by
  obtain ⟨H⟩ := h
  refine ⟨⟨⟨_, continuous_sweepFun (Z := I) (β := fun _ => x) continuous_const
    ⟨fun p => (H p).1, by fun_prop⟩ fun t s => (H (t, s)).2⟩, fun w => ?_, fun w => ?_⟩⟩
  · exact congrArg (fun a => sweepFun x a w.1)
      (funext fun s => congrArg Subtype.val (H.apply_zero s))
  · exact congrArg (fun a => sweepFun x a w.1)
      (funext fun s => congrArg Subtype.val (H.apply_one s))

/-- A map to a fibre extends to the cube if the map that it sweeps out does. -/
theorem exists_extension_of_sweep
    {a : C(Cube.boundary (Fin m), {z : f.HomotopyFiberOver y₀ // z.1.2 = x})}
    (L : C(I^(Fin (m + 1)), Y)) (hL : ∀ w : Cube.boundary (Fin (m + 1)), L w = sweep a w) :
    ∃ l : C(I^(Fin m), {z : f.HomotopyFiberOver y₀ // z.1.2 = x}),
      ∀ s : Cube.boundary (Fin m), l s = a s := by
  let Γ : C(I^(Fin m), C(I, Y)) := ContinuousMap.curry (L.comp
    ⟨fun z : (I^(Fin m)) × I => cubeCons z.2 z.1,
      (continuous_cubeCons m).comp (continuous_snd.prodMk continuous_fst)⟩)
  have hΓ : ∀ s (t : I), cubeCons t s ∈ Cube.boundary (Fin (m + 1)) →
      Γ s t = sweepFun x (fun s => (a s).1) (cubeCons t s) := fun s t h => hL ⟨_, h⟩
  have h0 : ∀ s, Γ s 0 = y₀ := fun s =>
    (hΓ s 0 ((mem_boundary_succ_iff _).2 (Or.inl (Or.inl rfl)))).trans (sweepFun_zero rfl)
  have h1 : ∀ s, Γ s 1 = f x := fun s =>
    (hΓ s 1 ((mem_boundary_succ_iff _).2 (Or.inl (Or.inr rfl)))).trans
      (sweepFun_one (fun s => (a s).2) rfl)
  refine ⟨⟨fun s => ⟨⟨(Γ s, x), h0 s, h1 s⟩, rfl⟩,
    ((Γ.continuous.prodMk continuous_const).subtype_mk _).subtype_mk _⟩, fun s => ?_⟩
  refine Subtype.ext (Subtype.ext (Prod.ext (ContinuousMap.ext fun t => ?_) (a s).2.symm))
  exact (hΓ s t ((mem_boundary_succ_iff _).2 (Or.inr s.2))).trans (sweepFun_of_mem s.2)

section Loop

variable {P : Type*} [TopologicalSpace P] {e e' : P}

open Classical in
/-- A map on the last face and a map on the other faces of the boundary of a cube glue, in
families. -/
theorem continuous_face {Z : Type*} [TopologicalSpace Z] {D : Z × (I^(Fin m)) → P}
    {E : Z × Cube.boundary (Fin (m + 1)) → P} (hD : Continuous D) (hE : Continuous E)
    (h : ∀ z, ∀ s : Cube.boundary (Fin (m + 1)), s.1 0 = 1 → cubeTail s.1 ∈ Cube.boundary (Fin m) →
      D (z, cubeTail s.1) = E (z, s)) :
    Continuous fun p : Z × Cube.boundary (Fin (m + 1)) =>
      if p.2.1 0 = 1 then D (p.1, cubeTail p.2.1) else E p := by
  have hw : Continuous fun p : Z × Cube.boundary (Fin (m + 1)) => p.2.1 :=
    continuous_subtype_val.comp continuous_snd
  have hw0 : Continuous fun p : Z × Cube.boundary (Fin (m + 1)) => p.2.1 0 :=
    (continuous_apply 0).comp hw
  have h0 : IsClosed {p : Z × Cube.boundary (Fin (m + 1)) |
      p.2.1 0 = 0 ∨ cubeTail p.2.1 ∈ Cube.boundary (Fin m)} :=
    (isClosed_eq hw0 continuous_const).union
      ((isClosed_boundary m).preimage ((continuous_cubeTail m).comp hw))
  have h1 : IsClosed {p : Z × Cube.boundary (Fin (m + 1)) | p.2.1 0 = 1} :=
    isClosed_eq hw0 continuous_const
  rw [← continuousOn_univ]
  refine ContinuousOn.mono (ContinuousOn.union_of_isClosed ?_ ?_ h0 h1) fun p _ => ?_
  · refine hE.continuousOn.congr fun p hp => ?_
    rcases hp with hp | hp
    · exact if_neg (by rw [hp]; exact zero_ne_one)
    · exact ite_eq_right_iff.2 fun h' => h p.1 p.2 h' hp
  · exact (hD.comp (continuous_fst.prodMk ((continuous_cubeTail m).comp hw))).continuousOn.congr
      fun p hp => if_pos hp
  · rcases (mem_boundary_succ_iff p.2.1).1 p.2.2 with (h | h) | h
    exacts [Or.inl (Or.inl h), Or.inr h, Or.inl (Or.inr h)]

open Classical in
/-- A generalized loop as a map of the boundary of the cube of one more dimension. -/
def face (δ : GenLoop (Fin m) P e) : C(Cube.boundary (Fin (m + 1)), P) :=
  ⟨fun s => if s.1 0 = 1 then δ (cubeTail s.1) else e,
    (continuous_face (Z := Unit) (D := fun p => δ p.2) (E := fun _ => e) (by fun_prop)
      continuous_const fun _ s _ => δ.2 _).comp (.prodMk_right ())⟩

/-- Loops that are homotopic along a path give homotopic maps of the boundary. -/
theorem homotopic_face_of_alongPath {γ : Path e e'} {δ : GenLoop (Fin m) P e}
    {δ' : GenLoop (Fin m) P e'} (h : AlongPath γ δ δ') : (face δ).Homotopic (face δ') := by
  classical
  obtain ⟨H, h0, h1, hb⟩ := h
  refine ⟨⟨⟨_, continuous_face (Z := I) (D := H) (E := fun p => γ p.1) H.continuous
    (γ.continuous.comp continuous_fst) fun t s _ => hb t _⟩, fun w => ?_, fun w => ?_⟩⟩
  · exact if_congr Iff.rfl (h0 _) γ.source
  · exact if_congr Iff.rfl (h1 _) γ.target

/-- Homotopic loops give homotopic maps of the boundary. -/
theorem homotopic_face {δ δ' : GenLoop (Fin m) P e} (h : GenLoop.Homotopic δ δ') :
    (face δ).Homotopic (face δ') := by
  obtain ⟨H⟩ := h
  exact homotopic_face_of_alongPath (γ := Path.refl e) ⟨H.toContinuousMap, H.apply_zero,
    H.apply_one, fun t y hy => (H.eq_fst t hy).trans (δ.2 y hy)⟩

/-- A generalized loop whose map of the boundary extends to the cube is null-homotopic. -/
theorem homotopic_const_of_face {δ : GenLoop (Fin m) P e} (l : C(I^(Fin (m + 1)), P))
    (hl : ∀ s : Cube.boundary (Fin (m + 1)), l s = face δ s) :
    GenLoop.Homotopic δ GenLoop.const := by
  classical
  have hl' : ∀ t y, cubeCons t y ∈ Cube.boundary (Fin (m + 1)) →
      l (cubeCons t y) = if t = 1 then δ y else e := fun t y h => hl ⟨_, h⟩
  refine ContinuousMap.HomotopicRel.symm ⟨{
    toFun := fun q => l (cubeCons q.1 q.2)
    continuous_toFun := l.continuous.comp (continuous_cubeCons m)
    map_zero_left := fun y => (hl' 0 y ((mem_boundary_succ_iff _).2 (Or.inl (Or.inl rfl)))).trans
      (if_neg zero_ne_one)
    map_one_left := fun y => (hl' 1 y ((mem_boundary_succ_iff _).2 (Or.inl (Or.inr rfl)))).trans
      (if_pos rfl)
    prop' := fun t y hy => ?_ }⟩
  refine (hl' t y ((mem_boundary_succ_iff _).2 (Or.inr hy))).trans ?_
  rw [show δ y = e from δ.2 y hy, ite_self]
  rfl

/-- **Every map of the boundary of a cube is homotopic to the map of a generalized loop** at a given
base point if the space is path connected. -/
theorem exists_homotopic_face [PathConnectedSpace P] (e : P)
    (a : C(Cube.boundary (Fin (m + 1)), P)) : ∃ δ : GenLoop (Fin m) P e, a.Homotopic (face δ) := by
  classical
  let κ : C(Cube.boundary (Fin (m + 1)) × I, Cube.boundary (Fin (m + 1))) :=
    (lowerRetr m).comp ((cubeContract (m + 1)).comp
      ((ContinuousMap.mk Subtype.val continuous_subtype_val).prodMap (ContinuousMap.id I)))
  have hκ0 : ∀ b : Cube.boundary (Fin (m + 1)), (cubeTail b.1, b.1 0) ∈ openBox m →
      κ (b, 0) = b := fun b hb => by
    change lowerRetr m (cubeContract (m + 1) (b.1, 0)) = b
    rw [cubeContract_zero]
    exact Subtype.ext (lowerRetr_of_mem hb)
  have hκ1 : ∀ b, κ (b, 1) = cornerZero m := fun b => by
    change lowerRetr m (cubeContract (m + 1) (b.1, 1)) = cornerZero m
    rw [cubeContract_one, lowerRetr_zero]
  let top : C(I^(Fin m), Cube.boundary (Fin (m + 1))) :=
    ⟨fun c => ⟨cubeCons 1 c, (mem_boundary_succ_iff _).2 (Or.inl (Or.inr rfl))⟩,
      ((continuous_cubeCons m).comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  obtain ⟨Φ, hΦ0, hΦb⟩ := exists_extension_of_boundary m (a.comp top)
    ((a.comp κ).comp ((top.comp (ContinuousMap.mk Subtype.val continuous_subtype_val)).prodMap
      (ContinuousMap.id I))) fun b => congrArg a (hκ0 (top b) (Or.inr b.2))
  let δ : GenLoop (Fin m) P (a (cornerZero m)) := ⟨Φ.comp ⟨fun c => (c, 1), by fun_prop⟩,
    fun c hc => (hΦb ⟨c, hc⟩ 1).trans (congrArg a (hκ1 _))⟩
  let γ : Path e (a (cornerZero m)) := PathConnectedSpace.somePath _ _
  refine ⟨transportLoop γ δ, ContinuousMap.Homotopic.trans ?_
    (homotopic_face_of_alongPath (alongPath_transportLoop γ δ)).symm⟩
  have htop : ∀ s : Cube.boundary (Fin (m + 1)), s.1 0 = 1 → top (cubeTail s.1) = s := fun s hs =>
    Subtype.ext ((congrArg (cubeCons · (cubeTail s.1)) hs.symm).trans (cubeCons_self s.1))
  refine ⟨⟨⟨_, continuous_face (Z := I) (D := fun q => Φ (q.2, q.1))
    (E := fun p => a (κ (p.2, p.1))) (by fun_prop) (by fun_prop) fun t s hs hs' =>
      (hΦb ⟨_, hs'⟩ t).trans (congrArg (fun s => a (κ (s, t))) (htop s hs))⟩, fun s => ?_,
        fun s => ?_⟩⟩
  · refine ite_eq_iff'.2 ⟨fun hs => ?_, fun hs => ?_⟩
    · exact (hΦ0 _).trans (congrArg a (htop s hs))
    · refine congrArg a (hκ0 s ?_)
      exact ((mem_boundary_succ_iff s.1).1 s.2).imp (fun h => h.resolve_right hs) id
  · exact if_congr Iff.rfl rfl (congrArg a (hκ1 s))

end Loop

/-- A map of `∂Iᵐ⁺¹` to a space with trivial `m`-th homotopy groups extends to the cube. -/
theorem exists_extension_of_subsingleton (h : ∀ y : Y, Subsingleton (π_ m Y y))
    (g : C(Cube.boundary (Fin (m + 1)), Y)) :
    ∃ L : C(I^(Fin (m + 1)), Y), ∀ b : Cube.boundary (Fin (m + 1)), L b = g b := by
  have hl : FibreLoopsTrivial (.const Y ()) m := fun _ y _ γ hγ _ => by
    obtain ⟨Ψ⟩ : GenLoop.Homotopic (⟨γ, hγ⟩ : GenLoop (Fin m) Y y) GenLoop.const :=
      Quotient.exact' ((h y).elim _ _)
    exact ⟨⟨fun z => Ψ (z.2, z.1), Ψ.continuous.comp (continuous_snd.prodMk continuous_fst)⟩,
      Ψ.apply_zero, Ψ.apply_one, fun c hc t => Ψ.eq_snd t hc, fun _ => rfl⟩
  obtain ⟨L, hL, -⟩ := hasFibreFillers_succ (isSerreFibration_const_unit Y) m hl () g fun _ => rfl
  exact ⟨L, hL⟩

/-- The `n`-th homotopy groups of the fibres of a homotopy fibre of a map to `Y` over the source are
trivial if the `(n + 1)`-st of `Y` are. -/
theorem subsingleton_homotopyFiberOver (h : ∀ y : Y, Subsingleton (π_ (m + 1) Y y))
    (e : {z : f.HomotopyFiberOver y₀ // z.1.2 = x}) :
    Subsingleton (π_ m {z : f.HomotopyFiberOver y₀ // z.1.2 = x} e) := by
  refine subsingleton_of_forall_eq (Quotient.mk' GenLoop.const) fun a => ?_
  obtain ⟨δ, rfl⟩ := Quotient.mk'_surjective a
  obtain ⟨L, hL⟩ := exists_extension_of_subsingleton h (sweep (face δ))
  obtain ⟨l, hl⟩ := exists_extension_of_sweep L hL
  exact Quotient.sound' (homotopic_const_of_face l hl)

end FibrewiseMap
