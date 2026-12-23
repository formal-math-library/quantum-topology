/-
A tight regluing of an exact surface is exact.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.SheetPotential
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.EvenExact
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.RegluingJumps

/-!
# Regluings of exact surfaces

Let the surface of `x` be exact and a regluing of it be tight.  A cocycle of exponent two on the
points of the layers has one change across each chord.  Along the curves where layers end a
function moves by these changes, so each layer has a function of the regions with these changes
inside it, none outside and the jumps of the function at its ends.  A component of the copies
shifted by a constant, the two agree along the chords, and with the cocycle they give a potential.

## Main results

* `NormalSurfaces.Haken.Naming.Regluing.IsPairing.isFlagSurface`: the new surface.
* `NormalSurfaces.Haken.Naming.Regluing.isExactSurface`: it is exact.
-/

open Equiv NormalSurface TetrahedralGluing FlagSurface

namespace NormalSurfaces.Haken.Naming.Regluing

variable {τ : Type} {x : τ × Fin 10 → ℕ} {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} {N : Naming g hx}
  {u : τ → Fin 4 → ZMod 2} (R : N.Regluing u) {e : Perm R.Node}

variable {R} in
/-- The points of the layers with the chords form a flag surface. -/
theorem IsPairing.isFlagSurface (he : R.IsPairing e) :
    IsFlagSurface e R.sidePerm R.sheetPerm where
  invol₀ := he.invol
  invol₁ n := R.sidePerm.apply_symm_apply n
  invol₂ n := R.sheetPerm.apply_symm_apply n
  ne₀ := he.ne
  ne₁ n h := (g.isFlagSurface hx).ne₁ n.1.2 (congrArg (fun m : R.Node => m.1.2) h)
  ne₂ n h := (g.isFlagSurface hx).ne₂ n.1.2 (congrArg (fun m : R.Node => m.1.2) h)
  comm := he.sheet
  ne₀₂ n h := g.partner_ne (n.1.2.tetrahedron, n.1.2.face)
    ((congrArg (fun m : R.Node => (m.1.2.tetrahedron, m.1.2.face)) h.symm).trans
      (Prod.ext (he.face_eq R n).1 (he.face_eq R n).2))

variable {H : Type} [CommGroup H]

open scoped Classical in
/-- The change of a layer across the change of the tetrahedron at a region. -/
private noncomputable def sheetValue (f : Bool × CellFlag x × ℕ → H) (ℓ : Bool)
    (p : CellFlag x × ℕ) : H :=
  if R.mem ℓ p = true then f (ℓ, p) * f (sheetSeg (g := g) (hx := hx) (ℓ, p)) else 1

open scoped Classical in
/-- The change of a layer across a trace. -/
private noncomputable def traceValue (s : CellFlag x × ℕ → H) (ℓ : Bool)
    (p : CellFlag x × ℕ) : H :=
  if N.IsTrace p.1 p.2 ∧ jumpsIn (R.mem ℓ) p then s p else 1

open scoped Classical in
/-- The changes across a trace along a step. -/
private theorem traceValue_step {s : CellFlag x × ℕ → H} {ℓ : Bool} {p r : CellFlag x × ℕ}
    (h : N.TraceStep p r) (d : H) (hd : jumpsIn (R.mem ℓ) p → s r = s p * d) :
    R.traceValue s ℓ r = R.traceValue s ℓ p * if jumpsIn (R.mem ℓ) p then d else 1 := by
  have hj := R.jumpsIn_congr (p := p) (q := r) (.rel _ _ h) ℓ
  by_cases h' : jumpsIn (R.mem ℓ) p
  · rw [traceValue, traceValue, if_pos h', if_pos ⟨h.isTrace.2, hj.1 h'⟩,
      if_pos ⟨h.isTrace.1, h'⟩, hd h']
  · rw [traceValue, traceValue, if_neg h', if_neg fun a => h' (hj.2 a.2),
      if_neg fun a => h' a.2, mul_one]

open scoped Classical in
/-- Round a crossing of a trace with a side between an arc and a point the changes agree. -/
private theorem traceValue_square (hH : ∀ a : H, a * a = 1)
    {f : Bool × CellFlag x × ℕ → H} (hf : ∀ a b, R.Link a b → f a = f b)
    {s : CellFlag x × ℕ → H} {ℓ : Bool} {φ : CellFlag x} {j : ℕ}
    (hc : CrossesSide φ N.arc N.point j)
    (hs₂ : jumpsIn (R.mem ℓ) (φ, j) → s (g.sheetFlip hx φ, j) = s (φ, j) *
        (f (ℓ, traceSide (φ, j) (presentSide (R.mem ℓ) (φ, j))) * f (sheetSeg (g := g) (hx := hx)
          (ℓ, traceSide (φ, j) (presentSide (R.mem ℓ) (φ, j)))))) :
    R.traceValue s ℓ (φ, j) * R.sheetValue f ℓ (φ, j + 1) =
      R.sheetValue f ℓ (φ, j) * R.traceValue s ℓ (g.sheetFlip hx φ, j) := by
  rw [R.traceValue_step (p := (φ, j)) (Or.inr (Or.inr ⟨hc, rfl⟩)) _ hs₂]
  by_cases hjump : jumpsIn (R.mem ℓ) (φ, j)
  · obtain ⟨h₁, h₀⟩ := hjump.mem_presentSide
    rw [if_pos hjump]
    generalize presentSide (R.mem ℓ) (φ, j) = i at h₁ h₀ ⊢
    generalize R.traceValue s ℓ (φ, j) = a
    have key : ∀ b : H, a = b * (a * b) := fun b => by
      rw [mul_left_comm, hH, mul_one]
    rcases Nat.mod_two_eq_zero_or_one j with hm | hm <;> cases i <;>
      simp [sheetValue, traceSide, hm] at h₁ h₀ ⊢ <;>
      simp [h₁, h₀] <;> exact key _
  · rw [if_neg hjump, mul_one]
    have hm : R.mem ℓ (φ, j) = R.mem ℓ (φ, j + 1) := not_not.1 hjump
    have he : R.sheetValue f ℓ (φ, j + 1) = R.sheetValue f ℓ (φ, j) := by
      by_cases h : R.mem ℓ (φ, j) = true
      · have hl : R.Link (ℓ, φ, j) (ℓ, φ, j + 1) := Or.inl ⟨rfl, hc, h, hm ▸ h⟩
        rw [sheetValue, sheetValue, if_pos h, if_pos (hm ▸ h), hf _ _ hl, Link.apply_sheetSeg hf hl]
      · rw [sheetValue, sheetValue, if_neg h, if_neg (hm ▸ h)]
    rw [he, mul_comm]

/-- The middles see one change. -/
private theorem sheetValue_middle {f : Bool × CellFlag x × ℕ → H}
    (hf : ∀ a b, R.Link a b → f a = f b) (ℓ : Bool) (φ : CellFlag x) :
    R.sheetValue f ℓ (φ.endFlip, flagHeight N.arc φ) =
      R.sheetValue f ℓ (φ, flagHeight N.arc φ) := by
  have hst : N.EndStep (φ, flagHeight N.arc φ) (φ.endFlip, flagHeight N.arc φ) :=
    ⟨(surrounds_self φ N.piece N.arc).2, rfl⟩
  have hm := R.patch ℓ _ _ (.rel _ _ (Or.inl hst))
  by_cases h : R.mem ℓ (φ, flagHeight N.arc φ) = true
  · have hl : R.Link (ℓ, φ, flagHeight N.arc φ) (ℓ, φ.endFlip, flagHeight N.arc φ) :=
      Or.inr (Or.inl ⟨rfl, rfl, h⟩)
    rw [sheetValue, sheetValue, if_pos h, if_pos (hm ▸ h), hf _ _ hl, Link.apply_sheetSeg hf hl]
  · rw [sheetValue, sheetValue, if_neg h, if_neg (hm ▸ h)]

open scoped Classical in
/-- The value of the cocycle at a point of a layer. -/
private noncomputable def pointValue (F : R.Node → H) (ℓ : Bool) (φ : CellFlag x) : H :=
  if h : R.mem ℓ (φ, flagHeight N.point φ) = true then F ⟨(ℓ, φ), h⟩ else 1

/-- The cocycle does not see the change of the face. -/
private theorem pointValue_sideFlip {F : R.Node → H} (hF : ∀ n, F (R.sidePerm n) = F n)
    (ℓ : Bool) (φ : CellFlag x) :
    R.pointValue F ℓ φ.sideFlip = R.pointValue F ℓ φ := by
  by_cases h : R.mem ℓ (φ, flagHeight N.point φ) = true
  · have h' : R.mem ℓ (φ.sideFlip, flagHeight N.point φ.sideFlip) = true :=
      R.mem_sideFlip (n := (ℓ, φ)) h
    rw [pointValue, pointValue, dif_pos h, dif_pos h']
    exact hF ⟨(ℓ, φ), h⟩
  · have h' : ¬ R.mem ℓ (φ.sideFlip, flagHeight N.point φ.sideFlip) = true := fun h' => h (by
      have := R.mem_sideFlip (n := (ℓ, φ.sideFlip)) h'
      simpa only [φ.sideFlip_sideFlip] using this)
    rw [pointValue, pointValue, dif_neg h, dif_neg h']

/-- At the points the change is that of the cocycle. -/
private theorem sheetValue_point (hH : ∀ a : H, a * a = 1) {f : Bool × CellFlag x × ℕ → H}
    {F : R.Node → H}
    (hnode : ∀ n, f (R.nodeSeg n) * f (R.nodeSeg (R.sheetPerm n)) = F n * F (R.sheetPerm n))
    (ℓ : Bool) (φ : CellFlag x) :
    R.sheetValue f ℓ (φ, flagHeight N.point φ) =
      (R.pointValue F ℓ φ)⁻¹ * R.pointValue F ℓ (g.sheetFlip hx φ) := by
  rw [inv_eq_of_mul_eq_one_right (hH (R.pointValue F ℓ φ))]
  by_cases h : R.mem ℓ (φ, flagHeight N.point φ) = true
  · have h' : R.mem ℓ (g.sheetFlip hx φ, flagHeight N.point (g.sheetFlip hx φ)) = true :=
      R.mem_sheetFlip (n := (ℓ, φ)) h
    have e := hnode ⟨(ℓ, φ), h⟩
    rw [R.nodeSeg_sheetPerm] at e
    rw [sheetValue, pointValue, pointValue, if_pos h, dif_pos h, dif_pos h']
    exact e
  · have h' : ¬ R.mem ℓ (g.sheetFlip hx φ, flagHeight N.point (g.sheetFlip hx φ)) = true :=
      fun h' => h (by
        have := R.mem_sheetFlip (n := (ℓ, g.sheetFlip hx φ)) h'
        simpa only [g.sheetFlip_sheetFlip hx φ] using this)
    rw [sheetValue, pointValue, pointValue, if_neg h, dif_neg h, dif_neg h', mul_one]

open scoped Classical in
/-- **A function of the regions for one layer**: it changes inside the layer by the values of
the chords and at its ends by the values of the ends. -/
private theorem exists_layerPotential
    (hx' : IsExactSurface (endPerm x) (TetrahedralGluing.sidePerm x) (g.sheetPerm hx))
    (hH : ∀ a : H, a * a = 1) {f : Bool × CellFlag x × ℕ → H}
    (hf : ∀ a b, R.Link a b → f a = f b) {F : R.Node → H}
    (hF : ∀ n, F (R.sidePerm n) = F n)
    (hnode : ∀ n, f (R.nodeSeg n) * f (R.nodeSeg (R.sheetPerm n)) = F n * F (R.sheetPerm n))
    {s : CellFlag x × ℕ → H} (ℓ : Bool)
    (hs₀ : ∀ φ j, CrossesSide φ N.piece N.arc j → jumpsIn (R.mem ℓ) (φ, j) →
      s (φ.endFlip, j) = s (φ, j))
    (hs₁ : ∀ φ j, CrossesSide φ N.piece N.point j → jumpsIn (R.mem ℓ) (φ, j) →
      s (φ.sideFlip, traceHeight φ (N.total φ) j) = s (φ, j))
    (hs₂ : ∀ φ j, CrossesSide φ N.arc N.point j → jumpsIn (R.mem ℓ) (φ, j) →
      s (g.sheetFlip hx φ, j) = s (φ, j) *
        (f (ℓ, traceSide (φ, j) (presentSide (R.mem ℓ) (φ, j))) * f (sheetSeg (g := g) (hx := hx)
          (ℓ, traceSide (φ, j) (presentSide (R.mem ℓ) (φ, j)))))) :
    ∃ q : CellFlag x × ℕ → H,
      (∀ p r, N.EndStep p r ∨ N.SideStep p r → q r = q p) ∧
      (∀ p r, N.SheetStep p r → q r = q p * if R.mem ℓ p = true then
        f (ℓ, p) * f (sheetSeg (g := g) (hx := hx) (ℓ, p)) else 1) ∧
      ∀ p, N.IsTrace p.1 p.2 →
        q (p.1, p.2 + 1) = q p * if jumpsIn (R.mem ℓ) p then s p else 1 := by
  have hone : ∀ {p r}, N.TraceStep p r → (jumpsIn (R.mem ℓ) p → s r = s p) →
      R.traceValue s ℓ r = R.traceValue s ℓ p := fun {p r} h hd => by
    rw [R.traceValue_step h 1 fun a => by rw [mul_one, hd a], ite_self, mul_one]
  obtain ⟨q, hq₀, hq₁, hq₂, hq⟩ := N.exists_sheetPotential hx'
    (fun φ j => R.traceValue s ℓ (φ, j)) (fun φ h => R.sheetValue f ℓ (φ, h)) (R.pointValue F ℓ)
    (fun φ j hj hj' => by
      have hc := crossesSide_of_surrounds hj hj'
      have hT := (isRegion_of_surrounds (N := N) (a := 0) (b := 2) hj').le_total N
      have h := hone (p := (φ, j)) (Or.inr (Or.inl ⟨hc, rfl⟩)) (hs₁ φ j hc)
      refine ⟨fun hcor => ?_, fun hcor => ?_⟩
      · rwa [traceHeight, if_pos hcor] at h
      · rw [traceHeight, if_neg hcor,
          show 2 * N.total φ - (j + 1) = 2 * N.total φ - 1 - j by omega] at h
        rw [h, inv_eq_of_mul_eq_one_right (hH _)])
    (fun φ j hj hj' => hone (p := (φ, j)) (Or.inl ⟨crossesSide_of_surrounds hj hj', rfl⟩)
      (hs₀ φ j (crossesSide_of_surrounds hj hj')))
    (fun φ j hj hj' => R.traceValue_square hH hf (crossesSide_of_surrounds hj hj')
      (hs₂ φ j (crossesSide_of_surrounds hj hj')))
    (fun φ => R.sheetValue_middle hf ℓ φ) (fun φ => R.pointValue_sideFlip hF ℓ φ)
    fun φ => R.sheetValue_point hH hnode ℓ φ
  refine ⟨fun p => q p.1 p.2, ?_, ?_, fun p hp => ?_⟩
  · intro p r h
    rcases h with ⟨h, e⟩ | ⟨h, e⟩
    · obtain rfl := e
      exact hq₀ p.1 p.2 h
    · obtain rfl := e
      dsimp only
      exact hq₁ p.1 p.2 h
  · intro p r h
    obtain ⟨h, rfl⟩ := h
    exact hq₂ p.1 p.2 h
  · show q p.1 (p.2 + 1) = _
    rw [hq, traceValue]
    simp only [hp, true_and]

variable {q : CellFlag x × ℕ → H} {ℓ : Bool} {d : CellFlag x × ℕ → H} {s : CellFlag x × ℕ → H}

open scoped Classical in
/-- Outside a layer its function is constant on every component. -/
private theorem absent_congr (hq₀ : ∀ p r, N.EndStep p r ∨ N.SideStep p r → q r = q p)
    (hq₂ : ∀ p r, N.SheetStep p r → q r = q p * if R.mem ℓ p = true then d p else 1)
    (hq : ∀ p, N.IsTrace p.1 p.2 →
      q (p.1, p.2 + 1) = q p * if jumpsIn (R.mem ℓ) p then s p else 1)
    {r r' : CellFlag x × ℕ} (h : R.componentSetoid ℓ r r') :
    (if R.mem ℓ r = true then 1 else q r) = if R.mem ℓ r' = true then 1 else q r' := by
  have hpatch : ∀ {r r'}, N.patchSetoid r r' →
      (if R.mem ℓ r = true then 1 else q r) = if R.mem ℓ r' = true then 1 else q r' := by
    intro r r' h
    induction h with
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    | rel p r h =>
      rw [← R.patch ℓ p r (.rel _ _ h)]
      by_cases hm : R.mem ℓ p = true
      · rw [if_pos hm, if_pos hm]
      rw [if_neg hm, if_neg hm]
      rcases h with h | h | h
      · exact (hq₀ _ _ (Or.inl h)).symm
      · exact (hq₀ _ _ (Or.inr h)).symm
      · rw [hq₂ _ _ h, if_neg hm, mul_one]
  induction h with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  | rel a b h =>
    rcases h with h | ⟨p, j, hp, hj, rfl, rfl⟩
    · exact hpatch h
    have h := hq p hp
    rw [if_neg hj, mul_one] at h
    have hm : R.mem ℓ p = R.mem ℓ (p.1, p.2 + 1) := not_not.1 hj
    rcases Nat.mod_two_eq_zero_or_one p.2 with h' | h' <;> cases j <;>
      simp [traceSide, h', h, hm]

open scoped Classical in
/-- At an end the function of a layer moves by the value of the end from the absent side. -/
private theorem eq_mul_of_jumpsIn (hH : ∀ a : H, a * a = 1)
    (hq : ∀ p, N.IsTrace p.1 p.2 →
      q (p.1, p.2 + 1) = q p * if jumpsIn (R.mem ℓ) p then s p else 1)
    {p : CellFlag x × ℕ} (hp : N.IsTrace p.1 p.2) (hj : jumpsIn (R.mem ℓ) p) (i : Bool) :
    q (traceSide p i) = q (traceSide p !i) * s p := by
  have h := hq p hp
  rw [if_pos hj] at h
  rcases Nat.mod_two_eq_zero_or_one p.2 with h' | h' <;> cases i <;>
    simp [traceSide, h', h, mul_assoc, hH]

open scoped Classical in
/-- A value of the rims of the copies that is constant on every trace curve belongs to the
components of the copies. -/
private theorem exists_copyShift (hR : R.IsTight) (v : CellFlag x × ℕ → H)
    (hv : ∀ p p', N.IsTrace p.1 p.2 → N.IsTrace p'.1 p'.2 → jumpsIn (R.mem true) p →
      jumpsIn (R.mem true) p' → N.traceSetoid p p' → v p = v p') :
    ∃ c : CellFlag x × ℕ → H, (∀ r r', R.componentSetoid true r r' → c r = c r') ∧
      ∀ r p, N.IsTrace p.1 p.2 → jumpsIn (R.mem true) p →
        R.componentSetoid true (traceSide p (presentSide (R.mem true) p)) r → c r = v p := by
  let Ends : CellFlag x × ℕ → Prop := fun r => ∃ p, N.IsTrace p.1 p.2 ∧
    jumpsIn (R.mem true) p ∧ R.componentSetoid true (traceSide p (presentSide (R.mem true) p)) r
  let c : CellFlag x × ℕ → H := fun r => if h : Ends r then v h.choose else 1
  have hc : ∀ r p, N.IsTrace p.1 p.2 → jumpsIn (R.mem true) p →
      R.componentSetoid true (traceSide p (presentSide (R.mem true) p)) r → c r = v p :=
    fun r p hp hj h => by
      have hr : Ends r := ⟨p, hp, hj, h⟩
      obtain ⟨hp', hj', h'⟩ := hr.choose_spec
      exact (dif_pos hr).trans (hv _ _ hp' hp hj' hj
        (hR.copy_boundary _ p hp' hp hj' hj (Setoid.trans' _ h' (Setoid.symm' _ h))))
  refine ⟨c, fun r r' h => ?_, hc⟩
  by_cases hr : Ends r
  · obtain ⟨p, hp, hj, h'⟩ := hr
    rw [hc r p hp hj h', hc r' p hp hj (Setoid.trans' _ h' h)]
  · have hr' : ¬ Ends r' := fun ⟨p, hp, hj, h'⟩ =>
      hr ⟨p, hp, hj, Setoid.trans' _ h' (Setoid.symm' _ h)⟩
    simp only [c, dif_neg hr, dif_neg hr']

/-- **A function of the intervals** that is one along each chord, kept across the change of the
face at the points and moved by the cocycle across the change of the tetrahedron. -/
private theorem exists_intervalPotential (hR : R.IsTight)
    (hx' : IsExactSurface (endPerm x) (TetrahedralGluing.sidePerm x) (g.sheetPerm hx))
    (hH : ∀ a : H, a * a = 1) {f : Bool × CellFlag x × ℕ → H}
    (hf : ∀ a b, R.Link a b → f a = f b) {F : R.Node → H} (hF : ∀ n, F (R.sidePerm n) = F n)
    (hnode : ∀ n, f (R.nodeSeg n) * f (R.nodeSeg (R.sheetPerm n)) = F n * F (R.sheetPerm n)) :
    ∃ Z : Bool × CellFlag x × ℕ → H, (∀ a b, R.Link a b → Z a = Z b) ∧
      (∀ n, Z (R.nodeSeg (R.sidePerm n)) = Z (R.nodeSeg n)) ∧
      ∀ n, Z (R.nodeSeg (R.sheetPerm n)) = Z (R.nodeSeg n) * (F n * F (R.sheetPerm n)) := by
  classical
  obtain ⟨s, hst, hs₀, hs₁, hs₂⟩ := R.exists_jumpValue hR hH hf hF hnode
  choose q hq₀ hq₂ hq using fun ℓ =>
    R.exists_layerPotential hx' hH hf hF hnode ℓ (hs₀ ℓ) (hs₁ ℓ) (hs₂ ℓ)
  -- the values on the absent sides
  let A : Bool → CellFlag x × ℕ → H := fun ℓ p => q ℓ (traceSide p !presentSide (R.mem ℓ) p)
  have hA : ∀ ℓ p p', jumpsIn (R.mem ℓ) p → jumpsIn (R.mem ℓ) p' →
      R.componentSetoid ℓ (traceSide p !presentSide (R.mem ℓ) p)
        (traceSide p' !presentSide (R.mem ℓ) p') → A ℓ p = A ℓ p' := fun ℓ p p' hj hj' h => by
    have h := R.absent_congr (hq₀ ℓ) (hq₂ ℓ) (hq ℓ) h
    rwa [if_neg (by simp [hj.mem_presentSide.2]), if_neg (by simp [hj'.mem_presentSide.2])] at h
  -- the shift of a component of the copies
  obtain ⟨c, hcc, hc⟩ := R.exists_copyShift hR (fun p => A false (N.twin p) * A true p)
    fun p p' hp hp' hj hj' h => congrArg₂ (· * ·)
      (hA false _ _ (hR.copy_twin p hp hj) (hR.copy_twin p' hp' hj') (by
        rw [R.presentSide_congr (N.twin_traceSetoid h)]
        exact .rel _ _ (Or.inl (N.patchSetoid_traceSide (N.twin_traceSetoid h) _))))
      (hA true p p' hj hj' (by
        rw [R.presentSide_congr h]
        exact .rel _ _ (Or.inl (N.patchSetoid_traceSide h _))))
  let Z : Bool × CellFlag x × ℕ → H := fun a => q a.1 a.2 * if a.1 = true then c a.2 else 1
  have hshift : ∀ (ℓ : Bool) {p r}, R.componentSetoid true p r →
      (if ℓ = true then c p else 1) = if ℓ = true then c r else 1 := fun ℓ p r h => by
    rw [hcc p r h]
  -- the value on the present side of an end
  have hpresent : ∀ ℓ p, N.IsTrace p.1 p.2 → jumpsIn (R.mem ℓ) p →
      Z (ℓ, traceSide p (presentSide (R.mem ℓ) p)) =
        (if ℓ = true then A false (N.twin p) else A false p) * s p := fun ℓ p hp hj => by
    simp only [Z]
    rw [R.eq_mul_of_jumpsIn hH (hq ℓ) hp hj (presentSide (R.mem ℓ) p)]
    cases ℓ
    · simp [A]
    · rw [if_pos rfl, if_pos rfl, hc _ p hp hj (Setoid.refl' _ _)]
      simp only [A]
      rw [mul_comm (A false (N.twin p)), mul_comm _ (s p), mul_assoc, ← mul_assoc (q _ _), hH,
        one_mul, mul_comm]
  have hlink : ∀ a b, R.Link a b → Z a = Z b := by
    rintro ⟨ℓ, φ, v⟩ b (⟨rfl, hcr, ha, hb⟩ | ⟨hv, rfl, ha⟩ | ⟨p, hcr, hj, hj', ha, hb⟩)
    · dsimp only at hcr ha hb
      have ht : N.IsTrace φ v := isTrace_of_crossesSide (a := 1) (b := 2) hcr
      have hn : ¬ jumpsIn (R.mem ℓ) (φ, v) := fun h => h (ha.trans hb.symm)
      simp only [Z]
      rw [hq ℓ (φ, v) ht, if_neg hn, mul_one]
      cases ℓ
      · rfl
      · rw [hcc (φ, v) (φ, v + 1)]
        refine .rel _ _ (Or.inr ⟨(φ, v), decide (v % 2 = 1), ht, hn, ?_, ?_⟩) <;>
          rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [traceSide, h]
    · dsimp only at hv
      have hst : N.EndStep (φ, v) (φ.endFlip, v) :=
        ⟨hv ▸ (surrounds_self φ N.piece N.arc).2, rfl⟩
      simp only [Z]
      rw [hq₀ ℓ _ _ (Or.inl hst), hshift ℓ (.rel _ _ (Or.inl (.rel _ _ (Or.inl hst))))]
    · obtain ⟨ℓ', ψ, w⟩ := b
      dsimp only at hj hj' ha hb
      have ht : N.IsTrace p.1 p.2 := isTrace_of_crossesSide (a := 1) (b := 2) hcr
      rw [ha, hb, hpresent ℓ p ht hj, hpresent ℓ' _ (N.isTrace_twin ht) hj', hst ℓ p ht hj]
      cases ℓ <;> cases ℓ'
      · refine congrArg (· * s p) ?_
        exact hA false p (N.twin p) hj hj' (hR.kept_twins p ht hj hj')
      · simp [N.twin_twin ht]
      · simp
      · exact absurd (R.layer_unique (N.isTrace_twin ht) (hR.copy_twin p ht hj) hj')
          Bool.false_ne_true
  refine ⟨Z, hlink, fun n => ?_, fun n => ?_⟩
  · obtain ⟨⟨ℓ, φ⟩, hn⟩ := n
    have hsg : R.nodeSeg (R.sidePerm ⟨(ℓ, φ), hn⟩) =
        (ℓ, φ.sideFlip, sideHeight φ (N.total φ) (flagHeight N.point φ)) := by
      rw [← (N.flagHeight_piece_sideFlip φ).2]
      rfl
    have hst : N.SideStep (φ, flagHeight N.point φ)
        (φ.sideFlip, sideHeight φ (N.total φ) (flagHeight N.point φ)) :=
      ⟨(surrounds_self φ N.piece N.point).2, rfl⟩
    show Z _ = Z (ℓ, φ, flagHeight N.point φ)
    rw [hsg]
    simp only [Z]
    rw [hq₀ ℓ _ _ (Or.inr hst), hshift ℓ (.rel _ _ (Or.inl (.rel _ _ (Or.inr (Or.inl hst)))))]
  · obtain ⟨⟨ℓ, φ⟩, hn⟩ := n
    have hsg : R.nodeSeg (R.sheetPerm ⟨(ℓ, φ), hn⟩) =
        (ℓ, g.sheetFlip hx φ, flagHeight N.point φ) := R.nodeSeg_sheetPerm _
    have hval := hnode ⟨(ℓ, φ), hn⟩
    rw [hsg] at hval
    have hst : N.SheetStep (φ, flagHeight N.point φ)
        (g.sheetFlip hx φ, flagHeight N.point φ) := ⟨(surrounds_self φ N.arc N.point).2, rfl⟩
    have hm : R.mem ℓ (φ, flagHeight N.point φ) = true := hn
    show Z _ = Z (ℓ, φ, flagHeight N.point φ) * _
    rw [hsg]
    simp only [Z]
    rw [hq₂ ℓ _ _ hst, if_pos hm, hshift ℓ (.rel _ _ (Or.inl (.rel _ _ (Or.inr (Or.inr hst))))),
      mul_right_comm]
    exact congrArg _ hval

/-- **A tight regluing of an exact surface is exact.** -/
theorem isExactSurface (hR : R.IsTight) (he : R.IsPairing e)
    (hx' : IsExactSurface (endPerm x) (TetrahedralGluing.sidePerm x) (g.sheetPerm hx)) :
    IsExactSurface e R.sidePerm R.sheetPerm := by
  refine isExactSurface_of_exponent_two he.isFlagSurface fun H _ hH F hF₁ hF₂ => ?_
  obtain ⟨f, hf, hnode⟩ := R.exists_chordValue he hH hF₂
  obtain ⟨Z, hlink, hside, hsheet⟩ := R.exists_intervalPotential hR hx' hH hf hF₁ hnode
  refine ⟨fun n => F n * Z (R.nodeSeg n), fun n => ?_, fun n => ?_, fun n => ?_⟩
  · show F (R.sidePerm n) * Z (R.nodeSeg (R.sidePerm n)) = F n * Z (R.nodeSeg n)
    rw [hF₁, hside]
  · show F (R.sheetPerm n) * Z (R.nodeSeg (R.sheetPerm n)) = F n * Z (R.nodeSeg n)
    rw [hsheet]
    calc F (R.sheetPerm n) * (Z (R.nodeSeg n) * (F n * F (R.sheetPerm n))) =
          (F (R.sheetPerm n) * F (R.sheetPerm n)) * (F n * Z (R.nodeSeg n)) := by ac_rfl
      _ = _ := by rw [hH, one_mul]
  · have hz : Z (R.nodeSeg (e n)) = Z (R.nodeSeg n) := by
      have : ∀ a b, R.chordSetoid a b → Z a = Z b := fun a b h =>
        (Setoid.eqvGen_le (s := Setoid.ker Z) hlink) h
      exact (this _ _ (he.chord n)).symm
    show (F n * Z (R.nodeSeg n))⁻¹ * (F (e n) * Z (R.nodeSeg (e n))) = _
    rw [hz, mul_inv_rev, mul_comm (Z _)⁻¹, mul_assoc, mul_comm (F (e n)), inv_mul_cancel_left]

end NormalSurfaces.Haken.Naming.Regluing
