import Canon.Lemmas.Soergel.Yified.CorrectionHomotopy
import Canon.Lemmas.Soergel.Yified.Lefschetz.Defs
import Canon.Lemmas.Soergel.Yified.Structure

/-!
# The algebra of the Lefschetz property

The Lefschetz property of an operator of tridegree `(4, 0, -2)` on a triply graded module passes
through isomorphisms and shifts of the grading, two terms of the long exact sequence of a mapping
cone give it to the third, a module gives it to its doublet, and it descends to the quotient by two
operators `X`, `Y` with `[F, X] = 0` and `[F, Y] = 2 X`.

## Main results

* `Soergel.IsLefschetz.shift`, `Soergel.IsLefschetz.congr`.
* `Soergel.isLefschetz_of_exact`, `Soergel.isLefschetz_cone`.
* `Soergel.IsLefschetz.doublet`, `Soergel.IsLefschetz.descent`.
-/

noncomputable section

namespace Soergel

namespace Internal

variable {k : Type*} [CommRing k] {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W]

/-- A map of fixed tridegree intertwines the projections onto the pieces. -/
theorem proj_tridegree {P : ℤ → ℤ → ℤ → Submodule k V} {Q : ℤ → ℤ → ℤ → Submodule k W}
    (hP : DirectSum.IsInternal fun p : ℤ × ℤ × ℤ => P p.1 p.2.1 p.2.2)
    (hQ : DirectSum.IsInternal fun p : ℤ × ℤ × ℤ => Q p.1 p.2.1 p.2.2) (f : V →ₗ[k] W)
    {da dj db : ℤ} (hf : ∀ a j b v, v ∈ P a j b → f v ∈ Q (a + da) (j + dj) (b + db))
    (a j b : ℤ) (v : V) :
    proj (fun p : ℤ × ℤ × ℤ => Q p.1 p.2.1 p.2.2) hQ (a + da, j + dj, b + db) (f v) =
      f (proj (fun p : ℤ × ℤ × ℤ => P p.1 p.2.1 p.2.2) hP (a, j, b) v) := by
  refine LinearMap.congr_fun (f := proj _ hQ (a + da, j + dj, b + db) ∘ₗ f)
    (g := f ∘ₗ proj _ hP (a, j, b)) (ext_of_isInternal _ hP ?_) v
  rintro ⟨a', j', b'⟩ w hw
  simp only [LinearMap.comp_apply]
  by_cases h : ((a, j, b) : ℤ × ℤ × ℤ) = (a', j', b')
  · cases h
    rw [proj_of_mem _ hP hw, proj_of_mem _ hQ (hf a j b w hw)]
  · rw [proj_of_mem_ne _ hP h hw, map_zero]
    refine proj_of_mem_ne _ hQ (j := (a' + da, j' + dj, b' + db)) (fun h' => h ?_)
      (hf a' j' b' w hw)
    simpa using h'

end Internal

section Pieces

variable {k : Type} [CommRing k] {U : Type*} [AddCommGroup U] [Module k U]

theorem OperatorHomology.mem_piece_iff {D : Module.End k U} {P : ℤ → ℤ → ℤ → Submodule k U}
    {a j b : ℤ} {z : OperatorHomology D} :
    z ∈ OperatorHomology.piece D P a j b ↔
      ∃ v : ↥(LinearMap.ker D), v.1 ∈ P a j b ∧ Submodule.Quotient.mk v = z :=
  Iff.rfl

/-- A power of an operator of tridegree `(4, 0, -2)` has `m` times its tridegree. -/
theorem pow_apply_mem {P : ℤ → ℤ → ℤ → Submodule k U} {F : Module.End k U}
    (hF : ∀ a j b v, v ∈ P a j b → F v ∈ P (a + 4) j (b - 2)) :
    ∀ (m : ℕ) {a j b : ℤ} {v : U}, v ∈ P a j b → (F ^ m) v ∈ P (a + 4 * m) j (b - 2 * m)
  | 0, a, j, b, v, hv => by simpa using hv
  | m + 1, a, j, b, v, hv => by
    rw [pow_succ', Module.End.mul_apply,
      show a + 4 * ((m + 1 : ℕ) : ℤ) = a + 4 * m + 4 by push_cast; ring,
      show b - 2 * ((m + 1 : ℕ) : ℤ) = b - 2 * m - 2 by push_cast; ring]
    exact hF _ _ _ _ (pow_apply_mem hF m hv)

/-- The action on homology has the tridegree of the operator. -/
theorem OperatorHomology.act_mem_piece {D F : Module.End k U} {P : ℤ → ℤ → ℤ → Submodule k U}
    (hF : Commute D F) (hFd : ∀ a j b v, v ∈ P a j b → F v ∈ P (a + 4) j (b - 2)) :
    ∀ a j b z, z ∈ OperatorHomology.piece D P a j b →
      OperatorHomology.act F hF z ∈ OperatorHomology.piece D P (a + 4) j (b - 2) := by
  rintro a j b _ ⟨v, hv, rfl⟩
  exact ⟨_, hFd a j b v.1 hv, rfl⟩

end Pieces

section Linear

variable {k : Type} [CommRing k] {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W]

theorem apply_pow_apply {f : V →ₗ[k] W} {F : Module.End k V} {G : Module.End k W}
    (h : ∀ v, f (F v) = G (f v)) : ∀ (m : ℕ) (v : V), f ((F ^ m) v) = (G ^ m) (f v)
  | 0, _ => rfl
  | m + 1, v => by
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, h, apply_pow_apply h m]

/-- The Lefschetz property for shifted pieces. -/
theorem IsLefschetz.shift {P : ℤ → ℤ → ℤ → Submodule k V} {F : Module.End k V} {γ : ℤ}
    (h : IsLefschetz F P γ) (da dj db : ℤ) :
    IsLefschetz F (fun a j b => P (a + da) (j + dj) (b + db)) (γ - da - 2 * dj) := fun a j b m hw =>
  by simpa only [add_right_comm a da, sub_add_eq_add_sub] using
    h (a + da) (j + dj) (b + db) m (by linarith)

/-- The Lefschetz property passes through an equivariant isomorphism of graded modules. -/
theorem IsLefschetz.congr {P : ℤ → ℤ → ℤ → Submodule k V} {Q : ℤ → ℤ → ℤ → Submodule k W}
    {F : Module.End k V} {F' : Module.End k W} {γ : ℤ} (e : V ≃ₗ[k] W)
    (hF : e.toLinearMap ∘ₗ F = F' ∘ₗ e.toLinearMap)
    (hP : ∀ a j b, (P a j b).map e.toLinearMap = Q a j b) (h : IsLefschetz F P γ) :
    IsLefschetz F' Q γ := by
  intro a j b m hw
  have he : ∀ v, e ((F ^ m) v) = (F' ^ m) (e v) :=
    apply_pow_apply (f := e.toLinearMap) (LinearMap.congr_fun hF) m
  obtain ⟨hm, hi, hs⟩ := h a j b m hw
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    rw [SetLike.mem_coe, ← hP] at hw ⊢
    obtain ⟨v, hv, rfl⟩ := hw
    exact ⟨_, hm hv, he v⟩
  · intro w₁ h₁ w₂ h₂ heq
    rw [SetLike.mem_coe, ← hP] at h₁ h₂
    obtain ⟨v₁, hv₁, rfl⟩ := h₁
    obtain ⟨v₂, hv₂, rfl⟩ := h₂
    refine congrArg e (hi hv₁ hv₂ (e.injective ?_))
    rw [he, he]
    exact heq
  · intro w hw
    rw [SetLike.mem_coe, ← hP] at hw
    obtain ⟨v', hv', rfl⟩ := hw
    obtain ⟨v, hv, rfl⟩ := hs hv'
    exact ⟨e v, by rw [SetLike.mem_coe, ← hP]; exact ⟨v, hv, rfl⟩, (he v).symm⟩

end Linear

section Exact

variable {k : Type} [CommRing k] {X Y Z : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y]
  [Module k Y] [AddCommGroup Z] [Module k Z]
  {PX : ℤ → ℤ → ℤ → Submodule k X} {PY : ℤ → ℤ → ℤ → Submodule k Y}
  {PZ : ℤ → ℤ → ℤ → Submodule k Z}

/-- In an exact triangle of graded modules with equivariant maps of tridegrees `(0, 0, p)`,
`(0, 0, q)`, `(0, 0, r)` two Lefschetz operators make the third one Lefschetz. -/
theorem isLefschetz_of_exact {FX : Module.End k X} {FY : Module.End k Y} {FZ : Module.End k Z}
    {f : X →ₗ[k] Y} {g : Y →ₗ[k] Z} {h : Z →ₗ[k] X} {p q r γ : ℤ}
    (hf : ∀ x, f (FX x) = FY (f x)) (hg : ∀ y, g (FY y) = FZ (g y))
    (hh : ∀ z, h (FZ z) = FX (h z))
    (hfP : ∀ a j b x, x ∈ PX a j b → f x ∈ PY a j (b + p))
    (hgP : ∀ a j b y, y ∈ PY a j b → g y ∈ PZ a j (b + q))
    (hhP : ∀ a j b z, z ∈ PZ a j b → h z ∈ PX a j (b + r))
    (hZd : ∀ a j b z, z ∈ PZ a j b → FZ z ∈ PZ (a + 4) j (b - 2))
    (exY : ∀ a j b, ∀ y ∈ PY a j (b + p), g y = 0 ↔ ∃ x ∈ PX a j b, f x = y)
    (exZ : ∀ a j b, ∀ z ∈ PZ a j (b + q), h z = 0 ↔ ∃ y ∈ PY a j b, g y = z)
    (exX : ∀ a j b, ∀ x ∈ PX a j (b + r), f x = 0 ↔ ∃ z ∈ PZ a j b, h z = x)
    (hX : IsLefschetz FX PX γ) (hY : IsLefschetz FY PY γ) : IsLefschetz FZ PZ γ := by
  intro a j b m hw
  have hfm := apply_pow_apply hf m
  have hgm := apply_pow_apply hg m
  have hhm := apply_pow_apply hh m
  obtain ⟨-, -, hX₁⟩ := hX a j (b - q - p) m hw
  obtain ⟨-, hY₁, hY₁'⟩ := hY a j (b - q) m hw
  obtain ⟨-, hX₂, hX₂'⟩ := hX a j (b + r) m hw
  obtain ⟨-, hY₂, -⟩ := hY a j (b + r + p) m hw
  refine ⟨fun z hz => pow_apply_mem hZd m hz, fun z₁ h₁ z₂ h₂ heq => ?_, fun z' hz' => ?_⟩
  · rw [← sub_eq_zero]
    have hz : z₁ - z₂ ∈ PZ a j b := sub_mem h₁ h₂
    have h0 : (FZ ^ m) (z₁ - z₂) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr heq
    generalize z₁ - z₂ = z at hz h0
    have hhz : h z = 0 :=
      hX₂ (hhP a j b z hz) (zero_mem _) (by rw [← hhm, h0, map_zero, map_zero])
    obtain ⟨y, hy, rfl⟩ := (exZ a j (b - q) z (by rwa [sub_add_cancel])).mp hhz
    obtain ⟨x', hx', hfx'⟩ := (exY (a + 4 * m) j (b - q - p - 2 * m) ((FY ^ m) y) (by
      rw [show b - q - p - 2 * m + p = b - q - 2 * m by ring]
      exact (hY a j (b - q) m hw).mapsTo hy)).mp (by rw [hgm, h0])
    obtain ⟨x, hx, rfl⟩ := hX₁ hx'
    have hfx : f x ∈ PY a j (b - q) := by simpa using hfP a j (b - q - p) x hx
    rw [hY₁ hy hfx (by rw [← hfm, hfx'])]
    exact (exY a j (b - q - p) (f x) (hfP a j (b - q - p) x hx)).mpr ⟨x, hx, rfl⟩
  · have hzr : h z' ∈ PX (a + 4 * m) j (b - 2 * m + r) := hhP _ _ _ _ hz'
    obtain ⟨x, hx, hxe⟩ := hX₂' (show h z' ∈ (PX (a + 4 * m) j (b + r - 2 * m) : Set X) by
      rw [add_sub_right_comm]; exact hzr)
    have hfx : f x = 0 := hY₂ (hfP a j (b + r) x hx) (zero_mem _) (by
      rw [← hfm, hxe, map_zero]
      exact (exX _ _ _ _ hzr).mpr ⟨z', hz', rfl⟩)
    obtain ⟨z, hz, rfl⟩ := (exX a j b x hx).mp hfx
    obtain ⟨y', hy', hgy'⟩ := (exZ (a + 4 * m) j (b - q - 2 * m) (z' - (FZ ^ m) z) (by
      rw [show b - q - 2 * m + q = b - 2 * m by ring]
      exact sub_mem hz' (pow_apply_mem hZd m hz))).mp (by
        rw [map_sub, hhm, hxe, sub_self])
    obtain ⟨y, hy, rfl⟩ := hY₁' hy'
    refine ⟨z + g y, add_mem hz (by simpa using hgP a j (b - q) y hy), ?_⟩
    rw [map_add, ← hgm, hgy', add_sub_cancel]

end Exact

section Cone

variable {k : Type} [CommRing k] {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] (D : Module.End k V) (E : Module.End k W) (φ : V →ₗ[k] W)

/-- The second summand of a cone, on homology. -/
def coneInclusion : OperatorHomology E →ₗ[k] OperatorHomology (coneEnd D φ (-E)) :=
  Submodule.mapQ _ _ ((LinearMap.inr k V W).restrict fun w hw => by
      simp_all [coneEnd_apply])
    (by
      rintro ⟨_, _⟩ ⟨w, rfl⟩
      exact ⟨(0, -w), show coneEnd D φ (-E) (0, -w) = ((0 : V), E w) by simp [coneEnd_apply]⟩)

variable {D E φ}

theorem coneInclusion_mk (w : ↥(LinearMap.ker E)) :
    coneInclusion D E φ (Submodule.Quotient.mk w) = Submodule.Quotient.mk
      ⟨((0 : V), w.1), by simp [coneEnd_apply, LinearMap.mem_ker.mp w.2]⟩ :=
  rfl

variable {F : Module.End k V} {G : Module.End k W} {H : V →ₗ[k] W}
  {P : ℤ → ℤ → ℤ → Submodule k V} {Q : ℤ → ℤ → ℤ → Submodule k W}

/-- Two of the three of a mapping cone with Lefschetz operators give the third, the pieces of the
cone being those of the source lowered by one and those of the target. -/
theorem isLefschetz_cone
    (hP : DirectSum.IsInternal fun p : ℤ × ℤ × ℤ => P p.1 p.2.1 p.2.2)
    (hQ : DirectSum.IsInternal fun p : ℤ × ℤ × ℤ => Q p.1 p.2.1 p.2.2)
    (hD : ∀ a j b v, v ∈ P a j b → D v ∈ P a j (b + 1))
    (hE : ∀ a j b v, v ∈ Q a j b → E v ∈ Q a j (b + 1))
    (hφ : ∀ a j b v, v ∈ P a j b → φ v ∈ Q a j b)
    (hFd : ∀ a j b v, v ∈ P a j b → F v ∈ P (a + 4) j (b - 2))
    (hGd : ∀ a j b v, v ∈ Q a j b → G v ∈ Q (a + 4) j (b - 2))
    (hHd : ∀ a j b v, v ∈ P a j b → H v ∈ Q (a + 4) j (b - 3))
    (hc : E ∘ₗ φ = φ ∘ₗ D) (hF : Commute D F) (hG : Commute E G)
    (hFG : Commute (coneEnd D φ (-E)) (coneEnd F H G)) (γ : ℤ) :
    let K := fun a j b => (P a j (b + 1)).prod (Q a j b)
    let LV := IsLefschetz (OperatorHomology.act F hF) (OperatorHomology.piece D P) γ
    let LW := IsLefschetz (OperatorHomology.act G hG) (OperatorHomology.piece E Q) γ
    let LC := IsLefschetz (OperatorHomology.act _ hFG)
      (OperatorHomology.piece (coneEnd D φ (-E)) K) γ
    (LV → LW → LC) ∧ (LV → LC → LW) ∧ (LW → LC → LV) := by
  intro K LV LW LC
  set f := OperatorHomology.map φ hc with hf_def
  set g := coneInclusion D E φ
  set h := OperatorHomology.map (E := D) (LinearMap.fst k V W)
    (show D ∘ₗ LinearMap.fst k V W = LinearMap.fst k V W ∘ₗ coneEnd D φ (-E) from
      LinearMap.ext fun _ => rfl)
  -- the maps commute with the operators
  have hf : ∀ x, f (OperatorHomology.act F hF x) = OperatorHomology.act G hG (f x) := fun x => by
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      rw [hf_def, OperatorHomology.map_mk, OperatorHomology.map_mk, OperatorHomology.map_mk,
        OperatorHomology.map_mk, Submodule.Quotient.eq]
      refine ⟨H v.1, ?_⟩
      have e := LinearMap.congr_fun hFG.eq (v.1, 0)
      simp only [Module.End.mul_apply, coneEnd_apply, LinearMap.mem_ker.mp v.2, map_zero,
        add_zero, zero_add, LinearMap.neg_apply, Prod.mk.injEq] at e
      change E (H v.1) = φ (F v.1) - G (φ v.1)
      rw [← e.2]
      abel
  have hg : ∀ y, g (OperatorHomology.act G hG y) = OperatorHomology.act _ hFG (g y) := fun y => by
    induction y using Submodule.Quotient.induction_on with
    | H w =>
      exact congrArg Submodule.Quotient.mk
        (Subtype.ext (show ((0 : V), G w.1) = coneEnd F H G (0, w.1) by simp [coneEnd_apply]))
  have hh : ∀ z, h (OperatorHomology.act _ hFG z) = OperatorHomology.act F hF (h z) := fun z => by
    induction z using Submodule.Quotient.induction_on with
    | H v => rfl
  -- their tridegrees
  have hfP : ∀ a j b x, x ∈ OperatorHomology.piece D P a j b →
      f x ∈ OperatorHomology.piece E Q a j (b + 0) := by
    rintro a j b _ ⟨v, hv, rfl⟩
    exact ⟨_, by rw [add_zero]; exact hφ a j b v.1 hv, rfl⟩
  have hgP : ∀ a j b y, y ∈ OperatorHomology.piece E Q a j b →
      g y ∈ OperatorHomology.piece _ K a j (b + 0) := by
    rintro a j b _ ⟨w, hw, rfl⟩
    exact ⟨_, by rw [add_zero]; exact ⟨zero_mem _, hw⟩, rfl⟩
  have hhP : ∀ a j b z, z ∈ OperatorHomology.piece _ K a j b →
      h z ∈ OperatorHomology.piece D P a j (b + 1) := by
    rintro a j b _ ⟨v, hv, rfl⟩
    exact ⟨_, hv.1, rfl⟩
  have hCd : ∀ a j b z, z ∈ K a j b → coneEnd F H G z ∈ K (a + 4) j (b - 2) := by
    rintro a j b ⟨v, w⟩ ⟨hv, hw⟩
    refine ⟨?_, add_mem ?_ (hGd a j b w hw)⟩
    · simpa [coneEnd_apply, sub_add_eq_add_sub] using hFd a j (b + 1) v hv
    · simpa [show b + 1 - 3 = b - 2 by ring] using hHd a j (b + 1) v hv
  -- exactness
  have hDd : ∀ a j b v, v ∈ P a j b → D v ∈ P (a + 0) (j + 0) (b + 1) := fun a j b v hv => by
    simpa using hD a j b v hv
  have hEd : ∀ a j b v, v ∈ Q a j b → E v ∈ Q (a + 0) (j + 0) (b + 1) := fun a j b v hv => by
    simpa using hE a j b v hv
  have hφd : ∀ a j b v, v ∈ P a j b → φ v ∈ Q (a + 0) (j + 0) (b + 0) := fun a j b v hv => by
    simpa using hφ a j b v hv
  set πP := Internal.proj (fun p : ℤ × ℤ × ℤ => P p.1 p.2.1 p.2.2) hP
  set πQ := Internal.proj (fun p : ℤ × ℤ × ℤ => Q p.1 p.2.1 p.2.2) hQ
  have pD : ∀ a j b v, D (πP (a, j, b) v) = πP (a, j, b + 1) (D v) := fun a j b v => by
    simpa using (Internal.proj_tridegree hP hP D hDd a j b v).symm
  have pE : ∀ a j b v, E (πQ (a, j, b) v) = πQ (a, j, b + 1) (E v) := fun a j b v => by
    simpa using (Internal.proj_tridegree hQ hQ E hEd a j b v).symm
  have pφ : ∀ a j b v, φ (πP (a, j, b) v) = πQ (a, j, b) (φ v) := fun a j b v => by
    simpa using (Internal.proj_tridegree hP hQ φ hφd a j b v).symm
  have exY : ∀ a j b, ∀ y ∈ OperatorHomology.piece E Q a j (b + 0),
      g y = 0 ↔ ∃ x ∈ OperatorHomology.piece D P a j b, f x = y := by
    rintro a j b _ ⟨w, hw, rfl⟩
    replace hw : w.1 ∈ Q a j b := by rw [add_zero] at hw; exact hw
    constructor
    · intro h0
      obtain ⟨⟨v, u⟩, hu⟩ := (Submodule.Quotient.mk_eq_zero _).mp
        ((coneInclusion_mk w).symm.trans h0)
      obtain ⟨hu₁, hu₂⟩ : D v = 0 ∧ φ v + -E u = w.1 := by
        simpa [coneEnd_apply, Prod.ext_iff] using hu
      refine ⟨Submodule.Quotient.mk ⟨πP (a, j, b) v, ?_⟩,
        ⟨_, Internal.proj_mem _ hP (a, j, b) v, rfl⟩, ?_⟩
      · rw [LinearMap.mem_ker, pD, hu₁, map_zero]
      · rw [hf_def, OperatorHomology.map_mk]
        refine (Submodule.Quotient.eq _).mpr ⟨πQ (a, j, b - 1) u, ?_⟩
        change E (πQ (a, j, b - 1) u) = φ (πP (a, j, b) v) - w.1
        rw [pE, sub_add_cancel, pφ, ← Internal.proj_of_mem _ hQ (i := (a, j, b)) hw, ← map_sub,
          ← hu₂]
        congr 1
        abel
    · rintro ⟨_, ⟨v, -, rfl⟩, hx⟩
      rw [← hx, hf_def, Submodule.mkQ_apply, OperatorHomology.map_mk, coneInclusion_mk,
        Submodule.Quotient.mk_eq_zero]
      exact ⟨(v.1, 0), by simp [coneEnd_apply, LinearMap.mem_ker.mp v.2]⟩
  have exZ : ∀ a j b, ∀ z ∈ OperatorHomology.piece _ K a j (b + 0),
      h z = 0 ↔ ∃ y ∈ OperatorHomology.piece E Q a j b, g y = z := by
    rintro a j b _ ⟨⟨⟨v, w⟩, hvw⟩, hK, rfl⟩
    rw [add_zero] at hK
    obtain ⟨hv₀, hw₀⟩ : D v = 0 ∧ φ v + -E w = 0 := by
      simpa [coneEnd_apply] using hvw
    constructor
    · intro h0
      obtain ⟨u, hu⟩ := (Submodule.Quotient.mk_eq_zero _).mp h0
      have hu : D u = v := hu
      have hu' : D (πP (a, j, b) u) = v := by rw [pD, hu, Internal.proj_of_mem _ hP hK.1]
      have hker : w - φ (πP (a, j, b) u) ∈ LinearMap.ker E := by
        rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hc, LinearMap.comp_apply, hu',
          sub_eq_zero]
        exact (eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact hw₀)).symm
      refine ⟨_, ⟨⟨_, hker⟩,
        sub_mem hK.2 (hφ _ _ _ _ (Internal.proj_mem _ hP (a, j, b) u)), rfl⟩, ?_⟩
      · refine (Submodule.Quotient.eq _).mpr ⟨(-πP (a, j, b) u, 0), ?_⟩
        change coneEnd D φ (-E) (-πP (a, j, b) u, 0) = ((0 : V), w - φ (πP (a, j, b) u)) - (v, w)
        simp [coneEnd_apply, hu']
    · rintro ⟨_, ⟨w', -, rfl⟩, hy⟩
      rw [← hy]
      exact (Submodule.Quotient.mk_eq_zero _).mpr (zero_mem _)
  have exX : ∀ a j b, ∀ x ∈ OperatorHomology.piece D P a j (b + 1),
      f x = 0 ↔ ∃ z ∈ OperatorHomology.piece _ K a j b, h z = x := by
    rintro a j b _ ⟨v, hv, rfl⟩
    replace hv : v.1 ∈ P a j (b + 1) := hv
    constructor
    · intro h0
      obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).mp h0
      have hw : E w = φ v.1 := hw
      have hker : (v.1, πQ (a, j, b) w) ∈ LinearMap.ker (coneEnd D φ (-E)) := by
        simp [coneEnd_apply, LinearMap.mem_ker.mp v.2, pE, hw,
          show πQ (a, j, b + 1) (φ v.1) = φ v.1 from
            Internal.proj_of_mem _ hQ (hφ a j (b + 1) v.1 hv)]
      exact ⟨_, ⟨⟨_, hker⟩, ⟨hv, Internal.proj_mem _ hQ (a, j, b) w⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨⟨v', w⟩, hvw⟩, -, rfl⟩, hz⟩
      obtain ⟨-, hw⟩ : D v' = 0 ∧ φ v' + -E w = 0 := by simpa [coneEnd_apply] using hvw
      rw [← hz, hf_def, Submodule.mkQ_apply, OperatorHomology.map_mk, OperatorHomology.map_mk,
        Submodule.Quotient.mk_eq_zero]
      exact ⟨w, (eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact hw)).symm⟩
  refine ⟨fun hV hW => ?_, fun hV hC => ?_, fun hW hC => ?_⟩
  · exact isLefschetz_of_exact hf hg hh hfP hgP hhP (OperatorHomology.act_mem_piece hFG hCd)
      exY exZ exX hV hW
  · exact isLefschetz_of_exact hh hf hg hhP hfP hgP (OperatorHomology.act_mem_piece hG hGd)
      exX exY exZ hC hV
  · exact isLefschetz_of_exact hg hh hf hgP hhP hfP (OperatorHomology.act_mem_piece hF hFd)
      exZ exX exY hW hC

end Cone

section Doublet

variable {k : Type} [Field k] [CharZero k] {V : Type*} [AddCommGroup V] [Module k V]
  {P : ℤ → ℤ → ℤ → Submodule k V}

omit [CharZero k] in
/-- The powers of the operator of a doublet. -/
theorem coneEnd_smul_id_pow_succ (F : Module.End k V) (c : k) :
    ∀ (m : ℕ) (z : V × V), ((coneEnd F (c • (LinearMap.id : V →ₗ[k] V)) F) ^ (m + 1)) z =
      ((F ^ (m + 1)) z.1, (((m : k) + 1) * c) • (F ^ m) z.1 + (F ^ (m + 1)) z.2)
  | 0, z => by simp [coneEnd_apply]
  | m + 1, z => by
    rw [pow_succ', Module.End.mul_apply, coneEnd_smul_id_pow_succ F c m, coneEnd_apply]
    simp only [LinearMap.smul_apply, map_add, map_smul,
      ← Module.End.mul_apply, ← pow_succ', Nat.cast_add, Nat.cast_one]
    refine Prod.ext rfl ?_
    module

/-- The doublet `(v, w) ↦ (F v, c v + F w)` of a Lefschetz operator is Lefschetz. -/
theorem IsLefschetz.doublet {F : Module.End k V} {γ : ℤ} (h : IsLefschetz F P γ) {c : k}
    (hc : c ≠ 0) (hFd : ∀ a j b v, v ∈ P a j b → F v ∈ P (a + 4) j (b - 2)) :
    IsLefschetz (coneEnd F (c • (LinearMap.id : V →ₗ[k] V)) F)
      (fun a j b => (P (a + 2) j (b - 1)).prod (P (a - 2) j (b + 1))) γ := by
  intro a j b m hw
  rcases m with _ | m
  · simpa [Module.End.one_eq_id] using Set.bijOn_id _
  push_cast at hw
  set l : k := ((m : k) + 1) * c
  have hl : l ≠ 0 := mul_ne_zero (Nat.cast_add_one_ne_zero m) hc
  -- the middle piece of the target, the first of the source and the second of the source
  obtain ⟨hA, hA₁, hA₂⟩ := h (a + 2) j (b - 1) m (by linarith)
  obtain ⟨hB, hB₁, hB₂⟩ := h (a - 2) j (b + 1) (m + 2) (by push_cast; linarith)
  have hT : ∀ z : V × V, ((coneEnd F (c • (LinearMap.id : V →ₗ[k] V)) F) ^ (m + 1)) z =
      (F ((F ^ m) z.1), l • (F ^ m) z.1 + (F ^ (m + 1)) z.2) := fun z => by
    rw [coneEnd_smul_id_pow_succ, pow_succ' F m, Module.End.mul_apply]
  have ht₁ : a + 4 * ((m + 1 : ℕ) : ℤ) + 2 = a + 2 + 4 * m + 4 := by push_cast; ring
  have hs₁ : b - 2 * ((m + 1 : ℕ) : ℤ) - 1 = b - 1 - 2 * m - 2 := by push_cast; ring
  have ht₂ : a + 4 * ((m + 1 : ℕ) : ℤ) - 2 = a + 2 + 4 * m := by push_cast; ring
  have hs₂ : b - 2 * ((m + 1 : ℕ) : ℤ) + 1 = b - 1 - 2 * m := by push_cast; ring
  have ht₃ : a - 2 + 4 * ((m + 2 : ℕ) : ℤ) = a + 2 + 4 * m + 4 := by push_cast; ring
  have hs₃ : b + 1 - 2 * ((m + 2 : ℕ) : ℤ) = b - 1 - 2 * m - 2 := by push_cast; ring
  rw [ht₃, hs₃] at hB hB₂
  have hmid : ∀ w ∈ P (a - 2) j (b + 1), (F ^ (m + 1)) w ∈ P (a + 2 + 4 * m) j (b - 1 - 2 * m) :=
    fun w hw => by
      convert pow_apply_mem hFd (m + 1) hw using 2 <;> push_cast <;> ring
  refine ⟨fun z hz => ?_, fun z₁ h₁ z₂ h₂ heq => ?_, fun t ht => ?_⟩
  · rw [hT]
    simp only [ht₁, hs₁, ht₂, hs₂]
    exact ⟨hFd _ _ _ _ (hA hz.1), add_mem (Submodule.smul_mem _ _ (hA hz.1)) (hmid _ hz.2)⟩
  · rw [← sub_eq_zero]
    have hz : z₁ - z₂ ∈ (P (a + 2) j (b - 1)).prod (P (a - 2) j (b + 1)) := sub_mem h₁ h₂
    have h0 := sub_eq_zero.mpr heq
    rw [← map_sub, hT] at h0
    generalize z₁ - z₂ = z at hz h0
    obtain ⟨e₁, e₂⟩ := Prod.mk_eq_zero.mp h0
    have e₃ := congrArg F e₂
    rw [map_add, map_smul, e₁, smul_zero, zero_add, map_zero, ← Module.End.mul_apply,
      ← pow_succ'] at e₃
    have hw₀ : z.2 = 0 := hB₁ hz.2 (zero_mem _) (by rw [e₃, map_zero])
    rw [hw₀, map_zero, add_zero, smul_eq_zero] at e₂
    have hv₀ : z.1 = 0 := hA₁ hz.1 (zero_mem _) (by rw [e₂.resolve_left hl, map_zero])
    exact Prod.ext hv₀ hw₀
  · simp only [ht₁, hs₁, ht₂, hs₂] at ht
    obtain ⟨w, hw', hwe⟩ := hB₂ (sub_mem (hFd _ _ _ _ ht.2) (Submodule.smul_mem _ l ht.1))
    obtain ⟨v, hv, hve⟩ := hA₂ (Submodule.smul_mem _ l⁻¹ (sub_mem ht.2 (hmid w hw')))
    refine ⟨(v, w), ⟨hv, hw'⟩, ?_⟩
    rw [hT, hve]
    refine Prod.ext ?_ (by simp [smul_inv_smul₀ hl])
    rw [pow_succ', Module.End.mul_apply] at hwe
    rw [map_smul, map_sub, hwe, sub_sub_cancel, inv_smul_smul₀ hl]

end Doublet

section Descent

variable {k : Type} [Field k] [CharZero k] {V : Type*} [AddCommGroup V] [Module k V]
  {P : ℤ → ℤ → ℤ → Submodule k V}

/-- The Lefschetz property descends to the quotient by the ranges of two operators `X`, `Y` of
tridegrees `(2, 0, 0)`, `(-2, 0, 2)` with `[F, X] = 0` and `[F, Y] = 2 X`. -/
theorem IsLefschetz.descent {F X Y : Module.End k V} {γ : ℤ} (h : IsLefschetz F P γ)
    (hP : DirectSum.IsInternal fun p : ℤ × ℤ × ℤ => P p.1 p.2.1 p.2.2)
    (hX : ∀ a j b v, v ∈ P a j b → X v ∈ P (a + 2) j b)
    (hY : ∀ a j b v, v ∈ P a j b → Y v ∈ P (a - 2) j (b + 2))
    (hFd : ∀ a j b v, v ∈ P a j b → F v ∈ P (a + 4) j (b - 2))
    (hFX : Commute F X) (hFY : F * Y - Y * F = (2 : k) • X)
    (hJ : ∀ z ∈ LinearMap.range X ⊔ LinearMap.range Y,
      F z ∈ LinearMap.range X ⊔ LinearMap.range Y) :
    IsLefschetz ((LinearMap.range X ⊔ LinearMap.range Y).mapQ _ F hJ)
      (fun a j b => (P a j b).map (LinearMap.range X ⊔ LinearMap.range Y).mkQ) γ := by
  set J := LinearMap.range X ⊔ LinearMap.range Y
  set T := coneEnd F ((2 : k) • (LinearMap.id : V →ₗ[k] V)) F
  set ρ : V × V →ₗ[k] V := Y ∘ₗ LinearMap.fst k V V + X ∘ₗ LinearMap.snd k V V
  have hρ : ∀ z, ρ (T z) = F (ρ z) := fun z => by
    have e₁ := LinearMap.congr_fun hFY z.1
    have e₂ := LinearMap.congr_fun hFX.eq z.2
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at e₁ e₂
    simp only [ρ, T, coneEnd_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_add, map_smul, e₂, ← e₁]
    abel
  have hρm := apply_pow_apply hρ
  intro a j b m hw
  have hm : ∀ v, (J.mapQ J F hJ ^ m) (J.mkQ v) = J.mkQ ((F ^ m) v) := fun v =>
    (apply_pow_apply (f := J.mkQ) (F := F) (fun _ => rfl) m v).symm
  obtain ⟨hFm, hF₁, hF₂⟩ := h a j b m hw
  refine ⟨?_, fun z₁ h₁ z₂ h₂ heq => ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨_, hFm hv, (hm v).symm⟩
  · rw [← sub_eq_zero]
    have hz := sub_mem h₁ h₂
    have h0 := sub_eq_zero.mpr heq
    rw [← map_sub] at h0
    generalize z₁ - z₂ = z at hz h0
    obtain ⟨v, hv, rfl⟩ := hz
    rw [hm, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_sup] at h0
    obtain ⟨_, ⟨r, rfl⟩, _, ⟨s, rfl⟩, hrs⟩ := h0
    obtain ⟨t, ht, htv⟩ : ∃ t : V × V,
        (t.1 ∈ P (a + 4 * m + 2) j (b - 2 * m - 2) ∧ t.2 ∈ P (a + 4 * m - 2) j (b - 2 * m)) ∧
          ρ t = (F ^ m) v := by
      set π := Internal.proj (fun p : ℤ × ℤ × ℤ => P p.1 p.2.1 p.2.2) hP
      have pX := Internal.proj_tridegree hP hP X (da := 2) (dj := 0) (db := 0)
        (fun a j b v hv => by simpa using hX a j b v hv) (a + 4 * m - 2) j (b - 2 * m) r
      have pY := Internal.proj_tridegree hP hP Y (da := -2) (dj := 0) (db := 2)
        (fun a j b v hv => by simpa [← sub_eq_add_neg] using hY a j b v hv)
        (a + 4 * m + 2) j (b - 2 * m - 2) s
      simp only [sub_add_cancel, add_zero, add_neg_cancel_right] at pX pY
      refine ⟨(π (a + 4 * m + 2, j, b - 2 * m - 2) s, π (a + 4 * m - 2, j, b - 2 * m) r),
        ⟨Internal.proj_mem _ hP (a + 4 * m + 2, j, b - 2 * m - 2) s,
          Internal.proj_mem _ hP (a + 4 * m - 2, j, b - 2 * m) r⟩, ?_⟩
      simp only [ρ, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
        LinearMap.snd_apply, π, ← pX, ← pY]
      rw [add_comm, ← map_add, hrs, Internal.proj_of_mem _ hP (hFm hv)]
    obtain ⟨-, -, hT⟩ := (h.doublet two_ne_zero hFd) a j (b - 1) m hw
    obtain ⟨u, hu, hut⟩ := hT (show t ∈
      ((P (a + 4 * m + 2) j (b - 1 - 2 * m - 1)).prod
        (P (a + 4 * m - 2) j (b - 1 - 2 * m + 1)) : Submodule k (V × V)) by
      rw [show b - 1 - 2 * (m : ℤ) - 1 = b - 2 * m - 2 by ring,
        show b - 1 - 2 * (m : ℤ) + 1 = b - 2 * m by ring]
      exact ht)
    have hu' : ρ u ∈ P a j b := add_mem
      (by
        have := hY _ _ _ _ hu.1
        rwa [add_sub_cancel_right, show b - 1 - 1 + 2 = b by ring] at this)
      (by simpa using hX _ _ _ _ hu.2)
    rw [hF₁ hv hu' (by rw [← hρm, hut, htv])]
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (add_mem (Submodule.mem_sup_right ⟨u.1, rfl⟩) (Submodule.mem_sup_left ⟨u.2, rfl⟩))
  · rintro _ ⟨v', hv', rfl⟩
    obtain ⟨v, hv, rfl⟩ := hF₂ hv'
    exact ⟨J.mkQ v, ⟨v, hv, rfl⟩, hm v⟩

end Descent

end Soergel
