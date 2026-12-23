/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.ConfigurationCoordinates
import Canon.Lemmas.OblomkovRozansky.ConfigurationSection
import Canon.Lemmas.OblomkovRozansky.CoordinatePresentations
import Canon.Lemmas.OblomkovRozansky.SectionRetraction

/-!
# Coordinates on the invariant functions in the frame of a copy

In the frame of the copy `c` the functions on `𝒳_ℓ` invariant under `GL_n` are the polynomials in
the entries of `g_c⁻¹ X g_c`, of `g_c⁻¹ g_k` for `k ≠ c` and of the `Y_k`, localised at the product
of the determinants. For `ℓ = 2` and `c = 0` these are the coordinates of `InvariantCoordinates`.

## Main definitions

* `OblomkovRozansky.FrameVar`, `OblomkovRozansky.frameHom`, `OblomkovRozansky.frameDet`.

## Main results

* `OblomkovRozansky.isInvariantCoordinates_frameHom`.
-/

noncomputable section

open Matrix MatrixFactorization MvPolynomial

namespace OblomkovRozansky

variable {n ℓ : ℕ}

/-- The coordinates of the invariant functions in the frame of the copy `c`. -/
abbrev FrameVar (n : ℕ) {ℓ : ℕ} (c : Fin ℓ) : Type :=
  (Fin n × Fin n) ⊕ ({k : Fin ℓ // k ≠ c} × Fin n × Fin n) ⊕ Root n ℓ

variable {c : Fin ℓ}

/-- A coordinate in the frame as one of the configurations. -/
def FrameVar.toConfig : FrameVar n c → ConfigVar n ℓ
  | .inl p => .inl p
  | .inr (.inl p) => .inr (.inl (p.1.1, p.2.1, p.2.2))
  | .inr (.inr a) => .inr (.inr ⟨(a.copy, a.row, a.col), a.row_lt_col⟩)

variable (c) in
/-- The substitution `g_c = 1`. -/
def frameSubst : MvPolynomial (ConfigVar n ℓ) ℂ →ₐ[ℂ] MvPolynomial (FrameVar n c) ℂ :=
  aeval fun v => match v with
    | .inl p => X (.inl p)
    | .inr (.inl p) => if h : p.1 = c then C ((1 : Matrix (Fin n) (Fin n) ℂ) p.2.1 p.2.2)
      else X (.inr (.inl (⟨p.1, h⟩, p.2.1, p.2.2)))
    | .inr (.inr p) => X (.inr (.inr ⟨p.1.1, p.1.2.1, p.1.2.2, p.2⟩))

theorem frameSubst_toConfig (v : FrameVar n c) : frameSubst c (X v.toConfig) = X v := by
  rcases v with p | ⟨⟨k, hk⟩, i, j⟩ | a <;> simp [frameSubst, FrameVar.toConfig, *]

variable (n c) in
/-- The evaluation of polynomials in the coordinates of the frame. -/
def frameHom : MvPolynomial (FrameVar n c) ℂ →ₐ[ℂ] (configurationSpace n ℓ).leftInvariants :=
  aeval fun v => (coordinateSection c).retraction ⟨coordValue v.toConfig, coordValue_mem _⟩

/-- The point moved to the frame of the copy `c`. -/
def framePoint (c : Fin ℓ) (z : (configurationSpace n ℓ).Point) : ConfigPoint n ℓ :=
  (coordinateSection c).frameInv z • z

theorem framePoint_g (c k : Fin ℓ) (z : (configurationSpace n ℓ).Point) :
    (framePoint c z).g k = (z.g c)⁻¹ * z.g k :=
  (smul_g ((coordinateSection c).frameInv z) z k).trans (by
    simp [StrongSection.frameInv, coordinateSection])

theorem framePoint_X (c : Fin ℓ) (z : (configurationSpace n ℓ).Point) :
    (framePoint c z).X = ((z.g c)⁻¹).val * z.X * (z.g c).val :=
  (smul_X ((coordinateSection c).frameInv z) z).trans (by
    simp [StrongSection.frameInv, coordinateSection])

theorem framePoint_Y (c k : Fin ℓ) (z : (configurationSpace n ℓ).Point) :
    (framePoint c z).Y k = z.Y k :=
  (smul_Y ((coordinateSection c).frameInv z) z k).trans (by
    simp [StrongSection.frameInv, coordinateSection])

theorem frameHom_apply (p : MvPolynomial (FrameVar n c) ℂ) (z : (configurationSpace n ℓ).Point) :
    (frameHom n c p).1 z = eval (fun v => coordValue v.toConfig (framePoint c z)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [frameHom, Pi.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    rw [map_mul, eval_mul, ← hp, eval_X]
    simp [frameHom, framePoint]

theorem eval_frameSubst (x : FrameVar n c → ℂ) (p : MvPolynomial (ConfigVar n ℓ) ℂ) :
    eval x (frameSubst c p) = eval (fun v => eval x (frameSubst c (X v))) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [frameSubst]
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp => rw [map_mul, map_mul, hp, map_mul, eval_X]

theorem eval_frameSubst_framePoint (z : (configurationSpace n ℓ).Point) (v : ConfigVar n ℓ) :
    eval (fun w => coordValue (FrameVar.toConfig w) (framePoint c z)) (frameSubst c (X v)) =
      coordValue v (framePoint c z) := by
  rcases v with p | ⟨k, i, j⟩ | p
  · simp [frameSubst, FrameVar.toConfig]
  · by_cases h : k = c
    · simp [frameSubst, h, coordValue, framePoint_g]
    · simp [frameSubst, h, FrameVar.toConfig]
  · simp [frameSubst, FrameVar.toConfig]

/-- The retraction of a polynomial in the coordinates is its substitution. -/
theorem frameHom_frameSubst (p : MvPolynomial (ConfigVar n ℓ) ℂ) :
    frameHom n c (frameSubst c p) = (coordinateSection c).retraction (coordinateHom n ℓ p) :=
  Subtype.ext (_root_.funext fun z => by
    rw [frameHom_apply, eval_frameSubst, _root_.funext (eval_frameSubst_framePoint (c := c) z),
      ← coordinateHom_apply]
    rfl)

variable (n c) in
/-- The product of the determinants in the frame. -/
def frameDet : MvPolynomial (FrameVar n c) ℂ :=
  frameSubst c (detProduct n ℓ)

variable (n c) in
theorem isUnit_frameHom_frameDet : IsUnit (frameHom n c (frameDet n c)) := by
  let := coordinateAlgebra n ℓ
  have := isLocalization_configRing n ℓ
  rw [frameDet, frameHom_frameSubst]
  exact (IsLocalization.Away.algebraMap_isUnit (S := configRing n ℓ) (detProduct n ℓ)).map
    (coordinateSection (n := n) c).retraction.toRingHom

/-- Values of the coordinates with invertible determinants are those of a point. -/
theorem exists_point_frame {x : FrameVar n c → ℂ} (h : eval x (frameDet n c) ≠ 0) :
    ∃ z : (configurationSpace n ℓ).Point, ∀ p, (frameHom n c p).1 z = eval x p := by
  rw [frameDet, eval_frameSubst] at h
  obtain ⟨z, hz⟩ := exists_point_of_eval_ne_zero h
  refine ⟨z, fun p => ?_⟩
  have hg : z.g c = 1 := by
    refine Units.ext (Matrix.ext fun i j => ?_)
    have h' := congrFun hz (.inr (.inl (c, i, j)))
    simpa [coordValue, frameSubst] using h'
  have hfix : framePoint c z = z := by
    refine ConfigPoint.ext ?_ (_root_.funext fun k => ?_)
      (_root_.funext fun k => framePoint_Y c k z)
    · rw [show (framePoint c z).X = _ from framePoint_X c z, hg]
      simp
    · rw [show (framePoint c z).g k = _ from framePoint_g c k z, hg]
      simp
  refine (frameHom_apply (c := c) p z).trans ?_
  rw [hfix]
  refine congrArg (fun y => eval y p) (_root_.funext fun v => ?_)
  exact (congrFun hz v.toConfig).trans (by rw [frameSubst_toConfig, eval_X])

variable (n c) in
theorem frameDet_ne_zero : frameDet n c ≠ 0 := fun h => by
  have hu := isUnit_frameHom_frameDet n c
  rw [h, map_zero] at hu
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.1 hu
  have hb' := congrFun (congrArg Subtype.val hb)
    ((⟨0, 1, 0, fun _ _ _ _ => rfl⟩ : ConfigPoint n ℓ) : (configurationSpace n ℓ).Point)
  simp at hb'
  exact zero_ne_one hb'

variable (n c) in
/-- The invariant functions are the localisation of the polynomials in the frame. -/
theorem isInvariantCoordinates_frameHom :
    IsInvariantCoordinates (frameHom n c) (frameDet n c) where
  exists_point _ h := exists_point_frame h
  localization := by
    let := (frameHom n c).toRingHom.toAlgebra
    refine ⟨fun ⟨y, k, hk⟩ => ?_, fun a => ?_, fun {x y} h => ⟨1, ?_⟩⟩
    · subst hk
      exact (map_pow (frameHom n c) _ k).symm ▸ (isUnit_frameHom_frameDet n c).pow k
    · obtain ⟨k, p, hp⟩ := exists_mul_detProduct_pow ⟨a.1, a.2.1⟩
      refine ⟨⟨frameSubst c p, ⟨frameDet n c ^ k, k, rfl⟩⟩,
        Subtype.ext (_root_.funext fun z => ?_)⟩
      show a.1 z * (frameHom n c (frameDet n c ^ k)).1 z = (frameHom n c (frameSubst c p)).1 z
      rw [frameDet, ← map_pow, frameHom_frameSubst, frameHom_frameSubst]
      show a.1 z * (coordinateHom n ℓ (detProduct n ℓ ^ k)).1 (framePoint c z) =
        (coordinateHom n ℓ p).1 (framePoint c z)
      rw [map_pow, ← hp]
      refine congrArg (· * _) ?_
      exact (congrFun (congrArg Subtype.val
        ((coordinateSection (n := n) c).retraction_of_mem a a.2.1)) z).symm
    · rw [Submonoid.coe_one, one_mul, one_mul]
      refine mul_left_cancel₀ (frameDet_ne_zero n c) (MvPolynomial.funext fun v => ?_)
      rw [map_mul, map_mul]
      by_cases hD : eval v (frameDet n c) = 0
      · rw [hD, zero_mul, zero_mul]
      · obtain ⟨z, hz⟩ := exists_point_frame hD
        exact congrArg _ (((hz x).symm.trans (congrFun (congrArg Subtype.val h) z)).trans (hz y))

variable (c) in
/-- The matrix of `g_c⁻¹ g_k` in the coordinates of the frame. -/
def frameG (k : Fin ℓ) : Matrix (Fin n) (Fin n) (MvPolynomial (FrameVar n c) ℂ) :=
  (gMatrix k).map (frameSubst c)

variable (c) in
/-- The variable of an entry of `g_c⁻¹ X g_c`. -/
abbrev frameXVar (i j : Fin n) : FrameVar n c :=
  .inl (i, j)

variable (c) in
/-- The variable of an entry of `g_c⁻¹ g_k`. -/
abbrev frameGVar {k : Fin ℓ} (hk : k ≠ c) (i j : Fin n) : FrameVar n c :=
  .inr (.inl (⟨k, hk⟩, i, j))

variable (c) in
/-- The variable of an entry of `Y_k` above the diagonal. -/
abbrev frameYVar (a : Root n ℓ) : FrameVar n c :=
  .inr (.inr a)

theorem frameG_apply_of_ne {k : Fin ℓ} (hk : k ≠ c) (i j : Fin n) :
    frameG c k i j = X (frameGVar c hk i j) := by
  simp [frameG, gMatrix, frameSubst, hk]

theorem frameHom_frameXVar (i j : Fin n) (z : (configurationSpace n ℓ).Point) :
    (frameHom n c (X (frameXVar c i j))).1 z = (((z.g c)⁻¹).val * z.X * (z.g c).val) i j := by
  rw [frameHom_apply, eval_X]
  show (framePoint c z).X i j = _
  rw [framePoint_X]

theorem frameHom_frameG (k : Fin ℓ) (i j : Fin n) (z : (configurationSpace n ℓ).Point) :
    (frameHom n c (frameG c k i j)).1 z = ((z.g c)⁻¹ * z.g k : GL (Fin n) ℂ).val i j := by
  rw [frameHom_apply, frameG, Matrix.map_apply, eval_frameSubst, gMatrix, Matrix.of_apply, eval_X,
    eval_frameSubst_framePoint, coordValue, framePoint_g]

theorem frameHom_frameYVar (a : Root n ℓ) (z : (configurationSpace n ℓ).Point) :
    (frameHom n c (X (frameYVar c a))).1 z = ConfigPoint.Y z a.copy a.row a.col := by
  rw [frameHom_apply, eval_X]
  show (framePoint c z).Y a.copy a.row a.col = _
  rw [framePoint_Y]

theorem det_frameG_dvd (k : Fin ℓ) : (frameG (n := n) c k).det ∣ frameDet n c := by
  rw [frameG, frameDet, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det]
  exact map_dvd _ (Finset.dvd_prod_of_mem (fun j => (gMatrix j).det) (Finset.mem_univ k))

/-- The determinants involve only the entries of the `g_c⁻¹ g_k`. -/
theorem frameDet_mem_supported : frameDet n c ∈ MvPolynomial.supported ℂ
    (Set.range fun p : {k : Fin ℓ // k ≠ c} × Fin n × Fin n => (.inr (.inl p) : FrameVar n c)) := by
  have hentry : ∀ (k : Fin ℓ) i j, frameG c k i j ∈ MvPolynomial.supported ℂ
      (Set.range fun p : {k : Fin ℓ // k ≠ c} × Fin n × Fin n =>
        (.inr (.inl p) : FrameVar n c)) := fun k i j => by
    by_cases h : k = c
    · rw [show frameG c k i j = C ((1 : Matrix (Fin n) (Fin n) ℂ) i j) by
        simp [frameG, gMatrix, frameSubst, h]]
      exact Subalgebra.algebraMap_mem _ _
    · rw [frameG_apply_of_ne h]
      exact Algebra.subset_adjoin ⟨_, ⟨(⟨k, h⟩, i, j), rfl⟩, rfl⟩
  rw [frameDet, detProduct, map_prod]
  refine Subalgebra.prod_mem _ fun k _ => ?_
  rw [AlgHom.map_det, Matrix.det_apply']
  exact sum_mem fun s _ => mul_mem (intCast_mem _ _)
    (Subalgebra.prod_mem _ fun j _ => hentry k _ _)

/-- The determinants are free of the entries of `g_c⁻¹ X g_c`. -/
theorem frameDet_mem_freeOf_frameXVar (i j : Fin n) :
    frameDet n c ∈ freeOf ℂ (frameXVar c i j) :=
  MvPolynomial.supported_mono (by rintro _ ⟨p, rfl⟩; simp) frameDet_mem_supported

/-- The determinants are free of the entries of the `Y_k`. -/
theorem frameDet_mem_freeOf_frameYVar (a : Root n ℓ) :
    frameDet n c ∈ freeOf ℂ (frameYVar c a) :=
  MvPolynomial.supported_mono (by rintro _ ⟨p, rfl⟩; simp) frameDet_mem_supported

/-- The determinants do not vanish identically where coordinates vanish that avoid the diagonals
of the `g_c⁻¹ g_k`. -/
theorem killVars_frameDet_ne_zero {K : Set (FrameVar n c)}
    (hK : ∀ (k : Fin ℓ) (hk : k ≠ c) i, frameGVar c hk i i ∉ K) :
    killVars K (frameDet n c) ≠ 0 := fun h => by
  let x : FrameVar n c → ℂ := fun v => match v with
    | .inr (.inl p) => (1 : Matrix (Fin n) (Fin n) ℂ) p.2.1 p.2.2
    | _ => 0
  have hx : Kᶜ.indicator x = x := _root_.funext fun v => by
    by_cases hv : v ∈ K
    · rw [Set.indicator_of_notMem (show v ∉ Kᶜ from not_not.2 hv)]
      rcases v with p | ⟨⟨k, hk⟩, i, j⟩ | a <;> simp only [x]
      rw [Matrix.one_apply_ne]
      rintro (rfl : i = j)
      exact hK k hk i hv
    · exact Set.indicator_of_mem (show v ∈ Kᶜ from hv) x
  have h' := congrArg (eval x) h
  rw [eval_killVars, hx, map_zero, frameDet, eval_frameSubst, detProduct, map_prod,
    Finset.prod_eq_zero_iff] at h'
  obtain ⟨k, -, hk⟩ := h'
  rw [eval_gMatrix_det] at hk
  refine one_ne_zero ((Matrix.det_one (n := Fin n) (R := ℂ)).symm.trans (Eq.trans ?_ hk))
  congr 1
  ext i j
  by_cases hkc : k = c <;> simp [frameSubst, hkc, x]

end OblomkovRozansky
