/-
Maps of fibrations that compress on the fibres.
-/
import Canon.Topology.Category.DeltaGenerated.Quillen.Fibre

/-!
# Maps of fibrations that compress on the fibres

Let `c : X → F` be a map over `B` of two Serre fibrations.  The paths in the fibres of `F` that
start on the image of `X` form a Serre fibration over `F` by their ends.  If `c` has the compression
property for maps of `(Iⁿ, ∂Iⁿ)` on every fibre, then every map `Iⁿ → F` lifts to such paths, with
a given lift on `∂Iⁿ`.

## Main definitions

* `FibrewiseMap.VerticalPath`: the paths in the fibres.
* `FibrewiseMap.fibreMap`: the map of the fibres over a point.

## Main results

* `FibrewiseMap.isSerreFibration_verticalEnd`: the ends of the paths.
* `FibrewiseMap.exists_lift_verticalEnd`: the lifts.
-/

open Topology unitInterval DeltaGeneratedQuillen

noncomputable section

namespace FibrewiseMap

variable {X F B : Type*} [TopologicalSpace X] [TopologicalSpace F] [TopologicalSpace B]

/-- The pairs of a point `x` of `X` and a path from `c x` in a fibre of `q : F → B`. -/
def VerticalPath (c : C(X, F)) (q : C(F, B)) : Type _ :=
  {z : X × C(I, F) // z.2 0 = c z.1 ∧ ∀ u, q (z.2 u) = q (c z.1)}

instance (c : C(X, F)) (q : C(F, B)) : TopologicalSpace (VerticalPath c q) :=
  inferInstanceAs (TopologicalSpace (Subtype _))

/-- The end of a path in a fibre. -/
def verticalEnd (c : C(X, F)) (q : C(F, B)) : C(VerticalPath c q, F) :=
  ⟨fun z => z.1.2 1, (ContinuousEvalConst.continuous_eval_const 1).comp
    (continuous_snd.comp continuous_subtype_val)⟩

/-- The map of the fibres over `b`. -/
def fibreMap (c : C(X, F)) (q : C(F, B)) (b : B) : C({x // q (c x) = b}, {w // q w = b}) :=
  ⟨fun x => ⟨c x, x.2⟩, (c.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- A Serre fibration lifts the homotopies of a retract of a cube. -/
theorem exists_lift_of_retract {A : Type*} [TopologicalSpace A] {q : C(F, B)}
    (hq : IsSerreFibration q) {n : ℕ} (i : C(A, I^(Fin n))) (r : C(I^(Fin n), A))
    (hr : ∀ a, r (i a) = a) (g : C(A, F)) (H : C(A × I, B)) (h0 : ∀ a, H (a, 0) = q (g a)) :
    ∃ G : C(A × I, F), (∀ a, G (a, 0) = g a) ∧ ∀ z, q (G z) = H z := by
  obtain ⟨G, hG0, hG⟩ := hq n (g.comp r) (H.comp (r.prodMap (ContinuousMap.id I)))
    fun z => h0 (r z)
  refine ⟨G.comp (i.prodMap (ContinuousMap.id I)), fun a => ?_, fun z => ?_⟩
  · exact (hG0 (i a)).trans (congrArg g (hr a))
  · refine (DFunLike.congr_fun hG (i z.1, z.2)).trans ?_
    exact congrArg H (Prod.ext (hr z.1) rfl)

variable {c : C(X, F)} {q : C(F, B)}

/-- The ends of the paths in the fibres form a Serre fibration. -/
theorem isSerreFibration_verticalEnd (hX : IsSerreFibration (q.comp c)) (hF : IsSerreFibration q) :
    IsSerreFibration (verticalEnd c q) := by
  classical
  intro m g H hH
  have hgc : Continuous fun d => (g d).1 := continuous_subtype_val.comp g.continuous
  -- the points of `X`
  obtain ⟨x, hx0, hx⟩ := hX m ⟨fun d => (g d).1.1, continuous_fst.comp hgc⟩ (q.comp H)
    fun d => (congrArg q (hH d)).trans ((g d).2.2 1)
  have hx' : ∀ z, q (c (x z)) = q (H z) := fun z => DFunLike.congr_fun hx z
  -- the paths on the open box
  let W := (I^(Fin m)) × ((I^(Fin 1)) × I)
  let φ : W → F := fun z =>
    if z.2.1 0 = 0 then c (x (z.1, z.2.2)) else
      if z.2.1 0 = 1 then H (z.1, z.2.2) else (g z.1).1.2 (z.2.1 0)
  have hφ0 : ∀ z : W, z.2.1 0 = 0 → φ z = c (x (z.1, z.2.2)) := fun z hz => if_pos hz
  have hφ1 : ∀ z : W, z.2.1 0 = 1 → φ z = H (z.1, z.2.2) := fun z hz =>
    (if_neg (by rw [hz]; exact one_ne_zero)).trans (if_pos hz)
  have hφ2 : ∀ z : W, z.2.2 = 0 → φ z = (g z.1).1.2 (z.2.1 0) := fun z hz => by
    by_cases h0 : z.2.1 0 = 0
    · rw [hφ0 z h0, hz, hx0, h0]
      exact (g z.1).2.1.symm
    · by_cases h1 : z.2.1 0 = 1
      · rw [hφ1 z h1, hz, hH, h1]
        rfl
      · exact (if_neg h0).trans (if_neg h1)
  have hc0 : Continuous fun z : W => z.2.1 0 :=
    (continuous_apply 0).comp (continuous_fst.comp continuous_snd)
  have hct : Continuous fun z : W => (z.1, z.2.2) :=
    continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have hA0 : IsClosed {z : W | z.2.1 0 = 0} := isClosed_eq hc0 continuous_const
  have hA1 : IsClosed {z : W | z.2.1 0 = 1} := isClosed_eq hc0 continuous_const
  have hA2 : IsClosed {z : W | z.2.2 = 0} :=
    isClosed_eq (continuous_snd.comp continuous_snd) continuous_const
  have hφ : ContinuousOn φ
      ({z : W | z.2.2 = 0} ∪ ({z : W | z.2.1 0 = 0} ∪ {z : W | z.2.1 0 = 1})) := by
    refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_ ?_ hA0 hA1) hA2
      (hA0.union hA1)
    · refine Continuous.continuousOn (f := fun z : W => (g z.1).1.2 (z.2.1 0)) ?_ |>.congr hφ2
      exact (continuous_snd.comp (hgc.comp continuous_fst)).eval hc0
    · exact (c.continuous.comp (x.continuous.comp hct)).continuousOn.congr hφ0
    · exact (H.continuous.comp hct).continuousOn.congr hφ1
  have hbox : ∀ z : W, z.2 ∈ openBox 1 →
      z ∈ {z : W | z.2.2 = 0} ∪ ({z : W | z.2.1 0 = 0} ∪ {z : W | z.2.1 0 = 1}) := by
    rintro z (h | ⟨i, h⟩)
    · exact Or.inl h
    · rw [Subsingleton.elim i 0] at h
      exact Or.inr h
  have hqφ : ∀ z : W, z.2 ∈ openBox 1 → q (φ z) = q (H (z.1, z.2.2)) := fun z hz => by
    rcases hbox z hz with h | h | h
    · rw [hφ2 z h, (g z.1).2.2, show z.2.2 = 0 from h, hH]
      exact ((g z.1).2.2 1).symm
    · rw [hφ0 z h, hx']
    · rw [hφ1 z h]
  -- the paths on the square
  let P : C(W, W) := (ContinuousMap.id _).prodMap (boxProj 1)
  let i : C(W, I^(Fin (m + 1 + 1))) := ⟨fun z => cubeCons z.2.2 (cubeCons (z.2.1 0) z.1),
    (continuous_cubeCons (m + 1)).comp ((continuous_snd.comp continuous_snd).prodMk
      ((continuous_cubeCons m).comp (hc0.prodMk continuous_fst)))⟩
  let r : C(I^(Fin (m + 1 + 1)), W) := ⟨fun w => (fun k => w k.succ.succ, fun _ => w 1, w 0), by
    fun_prop⟩
  obtain ⟨G, hG0, hG⟩ := exists_lift_of_retract hF i r
    (fun z => Prod.ext rfl (Prod.ext (funext fun k => by rw [Subsingleton.elim k 0]; rfl) rfl))
    ⟨fun z => φ (P z), hφ.comp_continuous P.continuous fun z => hbox _ (boxProj_mem z.2)⟩
    ⟨fun z => q (H (z.1.1, (raySweep 1 (z.1.2, z.2)).2)), q.continuous.comp (H.continuous.comp
      ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.comp
        ((raySweep 1).continuous.comp
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))))⟩
    (fun z => by
      change q (H (z.1, (raySweep 1 (z.2, 0)).2)) = q (φ (P z))
      rw [raySweep_zero, hqφ _ (boxProj_mem z.2)]
      rfl)
  let γ : C(W, F) := G.comp ⟨fun z => (P z, sweepTime z.2),
    P.continuous.prodMk ((continuous_sweepTime 1).comp continuous_snd)⟩
  have hγ : ∀ z : W, z.2 ∈ openBox 1 → γ z = φ z := fun z hz => by
    change G (P z, sweepTime z.2) = φ z
    have hP : P z = z := Prod.ext rfl (boxProj_of_mem hz)
    rw [sweepTime_eq_zero hz, hG0]
    change φ (P (P z)) = φ z
    rw [hP, hP]
  have hqγ : ∀ z : W, q (γ z) = q (H (z.1, z.2.2)) := fun z => by
    refine (hG _).trans ?_
    change q (H (z.1, (raySweep 1 (boxProj 1 z.2, sweepTime z.2)).2)) = _
    rw [raySweep_boxProj]
  let Γ : C((I^(Fin m)) × I, C(I, F)) :=
    (γ.comp ⟨fun z : ((I^(Fin m)) × I) × I => (z.1.1, (fun _ => z.2), z.1.2), by fun_prop⟩).curry
  have hΓ : ∀ z u, Γ z u = γ (z.1, (fun _ => u), z.2) := fun _ _ => rfl
  have h0 : ∀ z, Γ z 0 = c (x z) := fun z => by
    rw [hΓ, hγ _ (Or.inr ⟨0, Or.inl rfl⟩), hφ0 _ rfl]
  refine ⟨⟨fun z => ⟨(x z, Γ z), h0 z, fun u => ?_⟩,
    (x.continuous.prodMk Γ.continuous).subtype_mk _⟩, fun d => ?_, ContinuousMap.ext fun z => ?_⟩
  · change q (Γ z u) = q (c (x z))
    rw [hΓ, hqγ, hx']
  · refine Subtype.ext (Prod.ext (hx0 d) (ContinuousMap.ext fun u => ?_))
    change Γ (d, 0) u = (g d).1.2 u
    rw [hΓ, hγ _ (Or.inl rfl), hφ2 _ rfl]
  · change Γ z 1 = H z
    rw [hΓ, hγ _ (Or.inr ⟨0, Or.inr rfl⟩), hφ1 _ rfl]

/-- The map to a point is a Serre fibration. -/
theorem isSerreFibration_const_unit (Z : Type*) [TopologicalSpace Z] :
    IsSerreFibration (ContinuousMap.const Z ()) := fun _ u _ _ =>
  ⟨u.comp ContinuousMap.fst, fun _ => rfl, rfl⟩

/-- A homotopy of a map of the boundary of a cube extends to the cube if its start does. -/
theorem exists_extension_of_boundary {Z : Type*} [TopologicalSpace Z] (n : ℕ)
    (g : C(I^(Fin n), Z)) (K : C(Cube.boundary (Fin n) × I, Z))
    (h : ∀ b : Cube.boundary (Fin n), K (b, 0) = g b) :
    ∃ G : C((I^(Fin n)) × I, Z), (∀ z, G (z, 0) = g z) ∧
      ∀ (b : Cube.boundary (Fin n)) t, G (b, t) = K (b, t) := by
  obtain ⟨G, hG, hK, -⟩ := exists_lift_rel (isSerreFibration_const_unit Z) n g K
    (ContinuousMap.const _ ()) h (fun _ => rfl) fun _ _ => rfl
  exact ⟨G, hG, hK⟩

/-- The paths with a given end extend from the boundary of a cube if the map of the fibres over its
image has the compression property. -/
theorem exists_filler_verticalEnd {n : ℕ} {y : F} (h : IsCompressingAt (fibreMap c q (q y)) n)
    (f : C(Cube.boundary (Fin n), VerticalPath c q)) (hf : ∀ s, verticalEnd c q (f s) = y) :
    ∃ L : C(I^(Fin n), VerticalPath c q), (∀ b : Cube.boundary (Fin n), L b = f b) ∧
      ∀ z, verticalEnd c q (L z) = y := by
  classical
  have hf1 : ∀ s, (f s).1.2 1 = y := hf
  have hfc : Continuous fun s => (f s).1 := continuous_subtype_val.comp f.continuous
  have hqy : ∀ s, q (c (f s).1.1) = q y := fun s => by rw [← (f s).2.2 1, hf1]
  -- a contraction of the boundary values over the cube
  obtain ⟨Γ, hΓ0, hΓb⟩ := exists_extension_of_boundary (Z := {w // q w = q y}) n
    (ContinuousMap.const _ ⟨y, rfl⟩)
    ⟨fun z => ⟨(f z.1).1.2 (σ z.2), ((f z.1).2.2 _).trans (hqy z.1)⟩,
      Continuous.subtype_mk ((continuous_snd.comp (hfc.comp continuous_fst)).eval
        (continuous_symm.comp continuous_snd)) _⟩
    (fun s => Subtype.ext (by
      change (f s).1.2 (σ 0) = y
      rw [symm_zero, hf1]))
  -- the compression of its start
  obtain ⟨L, hL, ⟨K⟩⟩ := h ⟨fun s => ⟨(f s).1.1, hqy s⟩,
      (continuous_fst.comp hfc).subtype_mk _⟩ (Γ.comp ⟨fun z => (z, 1), by fun_prop⟩)
    (fun s => Subtype.ext (by
      change (Γ (s, 1)).1 = c (f s).1.1
      rw [hΓb]
      change (f s).1.2 (σ 1) = _
      rw [symm_one, (f s).2.1]))
  -- the boundary values on the cylinder
  let Φ : (I^(Fin (n + 1))) × I → {w // q w = q y} := fun z =>
    if z.1 0 = 0 then K (σ z.2, cubeTail z.1) else Γ (cubeTail z.1, σ (z.1 0))
  have hΦ0 : ∀ z : (I^(Fin (n + 1))) × I, z.1 0 = 0 → Φ z = K (σ z.2, cubeTail z.1) :=
    fun z hz => if_pos hz
  have hΦ1 : ∀ z : (I^(Fin (n + 1))) × I, z.1 0 = 1 ∨ cubeTail z.1 ∈ Cube.boundary (Fin n) →
      Φ z = Γ (cubeTail z.1, σ (z.1 0)) := fun z hz => by
    by_cases h0 : z.1 0 = 0
    · rw [hΦ0 z h0, h0, symm_zero]
      exact K.eq_snd _ (hz.resolve_left fun h1 => zero_ne_one (h0.symm.trans h1))
    · exact if_neg h0
  have hc0 : Continuous fun z : (I^(Fin (n + 1))) × I => z.1 0 :=
    (continuous_apply 0).comp continuous_fst
  have hct : Continuous fun z : (I^(Fin (n + 1))) × I => cubeTail z.1 :=
    (continuous_cubeTail n).comp continuous_fst
  have hΦ : ContinuousOn Φ ({z | z.1 0 = 0} ∪
      ({z | z.1 0 = 1} ∪ {z | cubeTail z.1 ∈ Cube.boundary (Fin n)})) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_eq hc0 continuous_const)
      ((isClosed_eq hc0 continuous_const).union ((isClosed_boundary n).preimage hct))
    · exact (K.continuous.comp ((continuous_symm.comp continuous_snd).prodMk
        hct)).continuousOn.congr hΦ0
    · exact (Γ.continuous.comp (hct.prodMk (continuous_symm.comp hc0))).continuousOn.congr hΦ1
  have hbd : ∀ w ∈ Cube.boundary (Fin (n + 1)), ∀ t, (w, t) ∈ {z : (I^(Fin (n + 1))) × I |
      z.1 0 = 0} ∪ ({z | z.1 0 = 1} ∪ {z | cubeTail z.1 ∈ Cube.boundary (Fin n)}) := by
    intro w hw t
    rcases (mem_boundary_succ_iff w).1 hw with (h | h) | h
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)]
  obtain ⟨G, -, hG⟩ := exists_extension_of_boundary (n + 1)
    (Γ.comp ⟨fun w => (cubeTail w, σ (w 0)),
      (continuous_cubeTail n).prodMk (continuous_symm.comp (continuous_apply 0))⟩)
    ⟨fun z : Cube.boundary (Fin (n + 1)) × I => Φ (z.1, z.2), hΦ.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      fun z => hbd _ z.1.2 _⟩
    (fun b => by
      rcases (mem_boundary_succ_iff b.1).1 b.2 with (h | h) | h
      · refine (hΦ0 _ h).trans ?_
        change K (σ 0, cubeTail b.1) = Γ (cubeTail b.1, σ (b.1 0))
        rw [h, symm_zero]
        exact K.apply_one _
      · exact hΦ1 _ (Or.inl h)
      · exact hΦ1 _ (Or.inr h))
  have hG' : ∀ u z, cubeCons u z ∈ Cube.boundary (Fin (n + 1)) →
      G (cubeCons u z, 1) = Φ (cubeCons u z, 1) := fun u z hz => hG ⟨_, hz⟩ 1
  -- the extension
  let P : C(I^(Fin n), C(I, F)) :=
    ContinuousMap.curry ⟨fun z : (I^(Fin n)) × I => (G (cubeCons z.2 z.1, 1)).1,
      continuous_subtype_val.comp (G.continuous.comp (((continuous_cubeCons n).comp
        (continuous_snd.prodMk continuous_fst)).prodMk continuous_const))⟩
  have hP : ∀ z u, P z u = (G (cubeCons u z, 1)).1 := fun _ _ => rfl
  have hP0 : ∀ z, P z 0 = c (L z).1 := fun z => by
    rw [hP, hG' _ _ ((mem_boundary_succ_iff _).2 (Or.inl (Or.inl rfl))), hΦ0 _ rfl]
    change (K (σ 1, z)).1 = _
    rw [symm_one]
    exact congrArg Subtype.val (K.apply_zero z)
  refine ⟨⟨fun z => ⟨((L z).1, P z), hP0 z, fun u => (G _).2.trans (L z).2.symm⟩,
    ((continuous_subtype_val.comp L.continuous).prodMk P.continuous).subtype_mk _⟩,
    fun s => Subtype.ext (Prod.ext (congrArg Subtype.val (hL s)) (ContinuousMap.ext fun u => ?_)),
    fun z => ?_⟩
  · change P s u = (f s).1.2 u
    rw [hP, hG' _ _ ((mem_boundary_succ_iff _).2 (Or.inr s.2)),
      hΦ1 (cubeCons u s.1, 1) (Or.inr s.2)]
    refine (congrArg Subtype.val (hΓb s (σ u))).trans ?_
    change (f s).1.2 (σ (σ u)) = _
    rw [symm_symm]
  · change P z 1 = y
    rw [hP, hG' _ _ ((mem_boundary_succ_iff _).2 (Or.inl (Or.inr rfl))), hΦ1 _ (Or.inl rfl)]
    change (Γ (z, σ 1)).1 = y
    rw [symm_one, hΓ0]
    rfl

/-- The paths with a given end extend from the boundary of a cube if the map of the fibres has the
compression property. -/
theorem hasFibreFillers_verticalEnd {n : ℕ} (h : ∀ b, IsCompressingAt (fibreMap c q b) n) :
    HasFibreFillers (verticalEnd c q) n := fun y =>
  exists_filler_verticalEnd (h (q y))

/-- A Serre fibration with fillers in dimension `n` in its fibre over `y` lifts every map of `Iⁿ`
that is homotopic to the constant map at `y`, with a given lift on the boundary. -/
theorem exists_lift_of_filler {p : C(X, F)} (hp : IsSerreFibration p) {n : ℕ} {y : F}
    (h : ∀ f : C(Cube.boundary (Fin n), X), (∀ b, p (f b) = y) →
      ∃ L : C(I^(Fin n), X), (∀ b : Cube.boundary (Fin n), L b = f b) ∧ ∀ z, p (L z) = y)
    (H : C((I^(Fin n)) × I, F)) (hH : ∀ z, H (z, 1) = y) (f : C(Cube.boundary (Fin n), X))
    (hf : ∀ b : Cube.boundary (Fin n), H (b, 0) = p (f b)) :
    ∃ L : C(I^(Fin n), X), (∀ b : Cube.boundary (Fin n), L b = f b) ∧ ∀ z, p (L z) = H (z, 0) := by
  -- the boundary is moved to the fibre over `y`, filled there and moved back
  obtain ⟨G, hG0, hG⟩ := exists_lift_boundary hp n f
    (H.comp (.prodMap ⟨Subtype.val, continuous_subtype_val⟩ (.id I))) hf
  have hG' : ∀ b t, p (G (b, t)) = H (b.1, t) := fun b t => DFunLike.congr_fun hG (b, t)
  obtain ⟨E, hE, hpE⟩ := h (G.comp ⟨fun b => (b, 1), by fun_prop⟩) fun b => (hG' b 1).trans (hH _)
  obtain ⟨L, -, hLb, hL⟩ := exists_lift_rel hp n E
    (G.comp ⟨fun z => (z.1, σ z.2), by fun_prop⟩) (H.comp ⟨fun z => (z.1, σ z.2), by fun_prop⟩)
    (fun b => (congrArg (fun t => G (b, t)) symm_zero).trans (hE b).symm)
    (fun z => (congrArg (fun t => H (z, t)) symm_zero).trans ((hH z).trans (hpE z).symm))
    fun b t => (hG' b (σ t)).symm
  refine ⟨L.comp ⟨fun z => (z, 1), by fun_prop⟩, fun b => (hLb b 1).trans ?_,
    fun z => (DFunLike.congr_fun hL (z, 1)).trans (congrArg (fun t => H (z, t)) symm_one)⟩
  change G (b, σ 1) = f b
  rw [symm_one, hG0]

/-- A Serre fibration with fillers in its fibres in dimension `n` lifts every map of `Iⁿ` with a
given lift on the boundary. -/
theorem exists_lift_of_hasFibreFillers {p : C(X, F)} (hp : IsSerreFibration p) {n : ℕ}
    (h : HasFibreFillers p n) (f : C(Cube.boundary (Fin n), X)) (H : C(I^(Fin n), F))
    (hH : ∀ b : Cube.boundary (Fin n), H b = p (f b)) :
    ∃ L : C(I^(Fin n), X), (∀ b : Cube.boundary (Fin n), L b = f b) ∧ p.comp L = H := by
  obtain ⟨L, hL, hpL⟩ := exists_lift_of_filler hp (h _) (H.comp (cubeContract n))
    (fun z => congrArg H (cubeContract_one z)) f
    fun b => (congrArg H (cubeContract_zero b.1)).trans (hH b)
  exact ⟨L, hL, ContinuousMap.ext fun z => (hpL z).trans (congrArg H (cubeContract_zero z))⟩

/-- **Lifts to the paths in the fibres.**  Let `c : X → F` be a map over `B` of two Serre fibrations
that has the compression property for `(Iⁿ, ∂Iⁿ)` on the fibres.  Then every map `Iⁿ → F` is the map
of ends of a family of paths in the fibres which start on the image of `X`, and this family may be
prescribed on `∂Iⁿ`. -/
theorem exists_lift_verticalEnd (hX : IsSerreFibration (q.comp c)) (hF : IsSerreFibration q) {n : ℕ}
    (h : ∀ b, IsCompressingAt (fibreMap c q b) n) (f : C(Cube.boundary (Fin n), VerticalPath c q))
    (H : C(I^(Fin n), F)) (hH : ∀ b : Cube.boundary (Fin n), H b = verticalEnd c q (f b)) :
    ∃ L : C(I^(Fin n), VerticalPath c q), (∀ b : Cube.boundary (Fin n), L b = f b) ∧
      (verticalEnd c q).comp L = H :=
  exists_lift_of_hasFibreFillers (isSerreFibration_verticalEnd hX hF)
    (hasFibreFillers_verticalEnd h) f H hH

end FibrewiseMap
