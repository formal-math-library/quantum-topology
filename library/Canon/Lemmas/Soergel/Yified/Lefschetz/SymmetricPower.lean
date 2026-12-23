import Canon.Lemmas.Soergel.Yified.Lefschetz.Algebra
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# The Lefschetz property with two variables adjoined

For variables `x`, `y` of tridegrees `(2, 0, 0)`, `(-2, 0, 2)` a Lefschetz operator `F` on `H`
gives the Lefschetz operator `F + 2 x ∂/∂y` on `H[x, y]`: the polynomials of degree less than
`d + 1` are constants and a quotient of the doublet of those of degree less than `d` by those of
degree less than `d - 1`.

## Main results

* `Soergel.isLefschetz_powerPiece`.
* `Soergel.IsLefschetz.of_components`: a module that is a sum of shifted copies of `H[x, y]`.
-/

noncomputable section

namespace Soergel

section Power

variable {k : Type} [Field k] {H : Type*} [AddCommGroup H] [Module k H]
  {P : ℤ → ℤ → ℤ → Submodule k H}

/-- The operator `F + 2 x ∂/∂y` on `H[x, y]`, the pair `(p, q)` standing for `x ^ p * y ^ q`. -/
def powerEnd (F : Module.End k H) : Module.End k ((ℕ × ℕ) →₀ H) :=
  Finsupp.lsum k fun pq => Finsupp.lsingle pq ∘ₗ F +
    (2 * (pq.2 : k)) • Finsupp.lsingle (pq.1 + 1, pq.2 - 1)

theorem powerEnd_single (F : Module.End k H) (p q : ℕ) (h : H) :
    powerEnd F (Finsupp.single (p, q) h) =
      Finsupp.single (p, q) (F h) + (2 * (q : k)) • Finsupp.single (p + 1, q - 1) h := by
  simp [powerEnd]

theorem powerEnd_apply_zero (F : Module.End k H) (z : (ℕ × ℕ) →₀ H) (q : ℕ) :
    powerEnd F z (0, q) = F (z (0, q)) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, Finsupp.add_apply, hz, hz']
  | single pq h =>
    obtain ⟨p', q'⟩ := pq
    simp [powerEnd_single, Finsupp.single_apply, apply_ite F]

theorem powerEnd_apply_succ (F : Module.End k H) (z : (ℕ × ℕ) →₀ H) (p q : ℕ) :
    powerEnd F z (p + 1, q) = F (z (p + 1, q)) + (2 * ((q : k) + 1)) • z (p, q + 1) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, Finsupp.add_apply, hz, hz', smul_add]; abel
  | single pq h =>
    obtain ⟨p', q'⟩ := pq
    rw [powerEnd_single, Finsupp.add_apply, Finsupp.smul_apply]
    simp only [Finsupp.single_apply, apply_ite F, map_zero, Prod.mk.injEq]
    rcases q' with _ | q'
    · simp
    · by_cases hh : p' = p ∧ q' = q
      · obtain ⟨rfl, rfl⟩ := hh
        simp
      · simp [hh]

/-- The part of `H[x, y]` of one tridegree. -/
def powerPiece (P : ℤ → ℤ → ℤ → Submodule k H) (a j b : ℤ) : Submodule k ((ℕ × ℕ) →₀ H) :=
  ⨅ pq : ℕ × ℕ, (P (a - 2 * pq.1 + 2 * pq.2) j (b - 2 * pq.2)).comap (Finsupp.lapply pq)

theorem mem_powerPiece {a j b : ℤ} {z : (ℕ × ℕ) →₀ H} :
    z ∈ powerPiece P a j b ↔ ∀ p q : ℕ, z (p, q) ∈ P (a - 2 * p + 2 * q) j (b - 2 * q) := by
  simp [powerPiece, Prod.forall]

/-- The part of one tridegree and of degree less than `d`. -/
def lowPiece (P : ℤ → ℤ → ℤ → Submodule k H) (d : ℕ) (a j b : ℤ) :
    Submodule k ((ℕ × ℕ) →₀ H) :=
  powerPiece P a j b ⊓ Finsupp.supported H k {pq : ℕ × ℕ | pq.1 + pq.2 < d}

theorem mem_lowPiece {d : ℕ} {a j b : ℤ} {z : (ℕ × ℕ) →₀ H} :
    z ∈ lowPiece P d a j b ↔ ∀ p q : ℕ,
      z (p, q) ∈ P (a - 2 * p + 2 * q) j (b - 2 * q) ∧ (d ≤ p + q → z (p, q) = 0) := by
  simp [lowPiece, mem_powerPiece, Finsupp.mem_supported', Prod.forall, forall_and]

theorem exists_mem_lowPiece {a j b : ℤ} {z : (ℕ × ℕ) →₀ H} (hz : z ∈ powerPiece P a j b) :
    ∃ d, ∀ d', d ≤ d' → z ∈ lowPiece P d' a j b := by
  refine ⟨z.support.sup fun pq => pq.1 + pq.2 + 1, fun d' hd => ⟨hz, ?_⟩⟩
  rw [SetLike.mem_coe, Finsupp.mem_supported']
  refine fun pq hpq => Finsupp.notMem_support_iff.mp fun h => hpq ?_
  have := Finset.le_sup (f := fun pq : ℕ × ℕ => pq.1 + pq.2 + 1) h
  show pq.1 + pq.2 < d'
  omega

theorem powerEnd_mem_powerPiece {F : Module.End k H}
    (hFd : ∀ a j b v, v ∈ P a j b → F v ∈ P (a + 4) j (b - 2)) {a j b : ℤ}
    {z : (ℕ × ℕ) →₀ H} (hz : z ∈ powerPiece P a j b) :
    powerEnd F z ∈ powerPiece P (a + 4) j (b - 2) := by
  rw [mem_powerPiece] at hz ⊢
  intro p q
  have hF := hFd _ _ _ _ (hz p q)
  rw [show a - 2 * (p : ℤ) + 2 * q + 4 = a + 4 - 2 * p + 2 * q by ring,
    show b - 2 * (q : ℤ) - 2 = b - 2 - 2 * q by ring] at hF
  rcases p with _ | p
  · rwa [powerEnd_apply_zero]
  · rw [powerEnd_apply_succ]
    refine add_mem hF (Submodule.smul_mem _ _ ?_)
    have := hz p (q + 1)
    push_cast at this ⊢
    rwa [show a + 4 - 2 * ((p : ℤ) + 1) + 2 * q = a - 2 * p + 2 * (q + 1) by ring,
      show b - 2 - 2 * (q : ℤ) = b - 2 * (q + 1) by ring]

theorem powerEnd_mem_lowPiece {F : Module.End k H}
    (hFd : ∀ a j b v, v ∈ P a j b → F v ∈ P (a + 4) j (b - 2)) {d : ℕ} :
    ∀ a j b v, v ∈ lowPiece P d a j b → powerEnd F v ∈ lowPiece P d (a + 4) j (b - 2) := by
  intro a j b z hz
  refine ⟨powerEnd_mem_powerPiece hFd hz.1, ?_⟩
  have h := (mem_lowPiece.mp hz)
  rw [SetLike.mem_coe, Finsupp.mem_supported']
  rintro ⟨p, q⟩ hpq
  simp only [Set.mem_ofPred_eq, not_lt] at hpq
  rcases p with _ | p
  · rw [powerEnd_apply_zero, (h 0 q).2 hpq, map_zero]
  · rw [powerEnd_apply_succ, (h (p + 1) q).2 hpq, (h p (q + 1)).2 (by omega), map_zero,
      smul_zero, add_zero]

/-- Multiplication by `x`. -/
abbrev shiftX : Module.End k ((ℕ × ℕ) →₀ H) :=
  Finsupp.lmapDomain H k fun pq : ℕ × ℕ => (pq.1 + 1, pq.2)

/-- Multiplication by `y`. -/
abbrev shiftY : Module.End k ((ℕ × ℕ) →₀ H) :=
  Finsupp.lmapDomain H k fun pq : ℕ × ℕ => (pq.1, pq.2 + 1)

theorem powerEnd_shiftX (F : Module.End k H) (z : (ℕ × ℕ) →₀ H) :
    powerEnd F (shiftX (k := k) z) = shiftX (k := k) (powerEnd F z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | single pq h => simp [powerEnd, Finsupp.mapDomain_add, Finsupp.mapDomain_single]

theorem powerEnd_shiftY (F : Module.End k H) (z : (ℕ × ℕ) →₀ H) :
    powerEnd F (shiftY (k := k) z) =
      shiftY (k := k) (powerEnd F z) + (2 : k) • shiftX (k := k) z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, hz, hz', smul_add]; abel
  | single pq h =>
    obtain ⟨p, q⟩ := pq
    rcases q with _ | q
    · simp [powerEnd_single]
    · simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, powerEnd_single,
        Finsupp.mapDomain_add, Finsupp.mapDomain_smul, Nat.add_sub_cancel, Nat.cast_add,
        Nat.cast_one]
      module

theorem shiftX_apply_zero (z : (ℕ × ℕ) →₀ H) (q : ℕ) : shiftX (k := k) z (0, q) = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by simp)

theorem shiftX_apply_succ (z : (ℕ × ℕ) →₀ H) (p q : ℕ) :
    shiftX (k := k) z (p + 1, q) = z (p, q) :=
  Finsupp.mapDomain_apply (fun _ _ h => by simpa [Prod.ext_iff] using h) z (p, q)

theorem shiftY_apply_zero (z : (ℕ × ℕ) →₀ H) (p : ℕ) : shiftY (k := k) z (p, 0) = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by simp)

theorem shiftY_apply_succ (z : (ℕ × ℕ) →₀ H) (p q : ℕ) :
    shiftY (k := k) z (p, q + 1) = z (p, q) :=
  Finsupp.mapDomain_apply (fun _ _ h => by simpa [Prod.ext_iff] using h) z (p, q)

theorem shiftX_mem_lowPiece {d : ℕ} {a j b : ℤ} {z : (ℕ × ℕ) →₀ H}
    (hz : z ∈ lowPiece P d a j b) : shiftX (k := k) z ∈ lowPiece P (d + 1) (a + 2) j b := by
  rw [mem_lowPiece] at hz ⊢
  intro p q
  rcases p with _ | p
  · rw [shiftX_apply_zero]
    exact ⟨zero_mem _, fun _ => rfl⟩
  · rw [shiftX_apply_succ]
    obtain ⟨h₁, h₂⟩ := hz p q
    refine ⟨?_, fun h => h₂ (by omega)⟩
    push_cast
    rwa [show a + 2 - 2 * ((p : ℤ) + 1) + 2 * q = a - 2 * p + 2 * q by ring]

theorem shiftY_mem_lowPiece {d : ℕ} {a j b : ℤ} {z : (ℕ × ℕ) →₀ H}
    (hz : z ∈ lowPiece P d a j b) :
    shiftY (k := k) z ∈ lowPiece P (d + 1) (a - 2) j (b + 2) := by
  rw [mem_lowPiece] at hz ⊢
  intro p q
  rcases q with _ | q
  · rw [shiftY_apply_zero]
    exact ⟨zero_mem _, fun _ => rfl⟩
  · rw [shiftY_apply_succ]
    obtain ⟨h₁, h₂⟩ := hz p q
    refine ⟨?_, fun h => h₂ (by omega)⟩
    push_cast
    rwa [show a - 2 - 2 * (p : ℤ) + 2 * (q + 1) = a - 2 * p + 2 * q by ring,
      show b + 2 - 2 * ((q : ℤ) + 1) = b - 2 * q by ring]

/-- The sum of the multiples by `y` and by `x`. -/
abbrev shiftSum : ((ℕ × ℕ) →₀ H) × ((ℕ × ℕ) →₀ H) →ₗ[k] ((ℕ × ℕ) →₀ H) :=
  (shiftY (k := k)).coprod (shiftX (k := k))

theorem shiftSum_mem_lowPiece {d : ℕ} {a j b : ℤ} {t : ((ℕ × ℕ) →₀ H) × ((ℕ × ℕ) →₀ H)}
    (ht : t ∈ (lowPiece P d (a + 2) j (b - 2)).prod (lowPiece P d (a - 2) j b)) :
    shiftSum (k := k) t ∈ lowPiece P (d + 1) a j b :=
  add_mem (by simpa using shiftY_mem_lowPiece ht.1) (by simpa using shiftX_mem_lowPiece ht.2)

/-- A polynomial without constant term is a sum of multiples by `y` and by `x`. -/
theorem exists_shiftSum_eq {d : ℕ} {a j b : ℤ} {z : (ℕ × ℕ) →₀ H}
    (hz : z ∈ lowPiece P (d + 1) a j b) (h₀ : z (0, 0) = 0) :
    ∃ t ∈ (lowPiece P d (a + 2) j (b - 2)).prod (lowPiece P d (a - 2) j b),
      shiftSum (k := k) t = z := by
  classical
  have hX : Function.Injective fun pq : ℕ × ℕ => (pq.1 + 1, pq.2) :=
    fun _ _ h => by simpa [Prod.ext_iff] using h
  have hY : Function.Injective fun pq : ℕ × ℕ => (pq.1, pq.2 + 1) :=
    fun _ _ h => by simpa [Prod.ext_iff] using h
  refine ⟨(Finsupp.comapDomain _ (z.filter fun pq => pq.1 = 0) hY.injOn,
    Finsupp.comapDomain _ z hX.injOn), ⟨mem_lowPiece.mpr fun p q => ?_,
    mem_lowPiece.mpr fun p q => ?_⟩, Finsupp.ext fun ⟨p, q⟩ => ?_⟩
  · obtain ⟨h₁, h₂⟩ := mem_lowPiece.mp hz p (q + 1)
    simp only [Finsupp.comapDomain_apply, Finsupp.filter_apply]
    split_ifs
    · refine ⟨?_, fun h => h₂ (by omega)⟩
      push_cast at h₁
      rwa [show a + 2 - 2 * (p : ℤ) + 2 * q = a - 2 * p + 2 * (q + 1) by ring,
        show b - 2 - 2 * (q : ℤ) = b - 2 * (q + 1) by ring]
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · obtain ⟨h₁, h₂⟩ := mem_lowPiece.mp hz (p + 1) q
    simp only [Finsupp.comapDomain_apply]
    refine ⟨?_, fun h => h₂ (by omega)⟩
    push_cast at h₁
    rwa [show a - 2 - 2 * (p : ℤ) + 2 * q = a - 2 * (p + 1) + 2 * q by ring]
  · rw [LinearMap.coprod_apply, Finsupp.add_apply]
    rcases p with _ | p <;> rcases q with _ | q
    · rw [shiftX_apply_zero, shiftY_apply_zero, add_zero, h₀]
    · rw [shiftX_apply_zero, shiftY_apply_succ, add_zero]
      simp
    · rw [shiftX_apply_succ, shiftY_apply_zero, zero_add]
      simp
    · rw [shiftX_apply_succ, shiftY_apply_succ]
      simp

/-- The kernel of the sum consists of the pairs `(x h, -y h)`. -/
theorem exists_of_shiftSum_eq_zero {d : ℕ} {a j b : ℤ} {t : ((ℕ × ℕ) →₀ H) × ((ℕ × ℕ) →₀ H)}
    (ht : t ∈ (lowPiece P d (a + 2) j (b - 2)).prod (lowPiece P d (a - 2) j b))
    (h₀ : shiftSum (k := k) t = 0) :
    ∃ h ∈ lowPiece P (d - 1) a j (b - 2), (shiftX (k := k) h, -shiftY (k := k) h) = t := by
  classical
  obtain ⟨g, f⟩ := t
  have hX : Function.Injective fun pq : ℕ × ℕ => (pq.1 + 1, pq.2) :=
    fun _ _ h => by simpa [Prod.ext_iff] using h
  have h₀' : ∀ p q, shiftY (k := k) g (p, q) + shiftX (k := k) f (p, q) = 0 := fun p q => by
    simpa using DFunLike.congr_fun h₀ (p, q)
  refine ⟨Finsupp.comapDomain _ g hX.injOn, mem_lowPiece.mpr fun p q => ?_, ?_⟩
  · obtain ⟨h₁, h₂⟩ := mem_lowPiece.mp ht.1 (p + 1) q
    simp only [Finsupp.comapDomain_apply]
    refine ⟨?_, fun h => h₂ (by omega)⟩
    push_cast at h₁
    rwa [show a - 2 * (p : ℤ) + 2 * q = a + 2 - 2 * (p + 1) + 2 * q by ring]
  · have hg : shiftX (k := k) (Finsupp.comapDomain _ g hX.injOn) = g := Finsupp.ext fun ⟨p, q⟩ => by
      rcases p with _ | p
      · rw [shiftX_apply_zero]
        have := h₀' 0 (q + 1)
        rwa [shiftX_apply_zero, shiftY_apply_succ, add_zero, eq_comm] at this
      · rw [shiftX_apply_succ, Finsupp.comapDomain_apply]
    refine Prod.ext hg (Finsupp.ext fun ⟨p, q⟩ => ?_)
    have h := h₀' (p + 1) q
    rw [shiftX_apply_succ] at h
    simp only [Finsupp.neg_apply]
    rw [eq_neg_of_add_eq_zero_right h]
    refine congrArg Neg.neg ?_
    rcases q with _ | q
    · rw [shiftY_apply_zero, shiftY_apply_zero]
    · rw [shiftY_apply_succ, shiftY_apply_succ, Finsupp.comapDomain_apply]

variable [CharZero k] {F : Module.End k H} {γ : ℤ}

theorem isLefschetz_lowPiece (h : IsLefschetz F P γ)
    (hFd : ∀ a j b v, v ∈ P a j b → F v ∈ P (a + 4) j (b - 2)) :
    ∀ d, IsLefschetz (powerEnd F) (lowPiece P d) γ := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro a j b m hw
  refine ⟨fun z hz => pow_apply_mem (powerEnd_mem_lowPiece hFd) m hz, ?_⟩
  have hbot : ∀ {a' b' : ℤ} {z : (ℕ × ℕ) →₀ H}, z ∈ lowPiece P 0 a' j b' → z = 0 :=
    fun hz => Finsupp.ext fun ⟨p, q⟩ => (mem_lowPiece.mp hz p q).2 (Nat.zero_le _)
  rcases d with _ | d
  · exact ⟨fun z hz z' hz' _ => (hbot hz).trans (hbot hz').symm,
      fun z hz => ⟨0, zero_mem _, (map_zero _).trans (hbot hz).symm⟩⟩
  set G := powerEnd F with hG
  set T := coneEnd G ((2 : k) • (LinearMap.id : ((ℕ × ℕ) →₀ H) →ₗ[k] _)) G with hT
  have hμ : ∀ t, shiftSum (k := k) (T t) = G (shiftSum (k := k) t) := fun t => by
    simp only [hT, hG, LinearMap.coprod_apply, coneEnd_apply, map_add, LinearMap.smul_apply,
      LinearMap.id_apply, map_smul, powerEnd_shiftX, powerEnd_shiftY]
    abel
  have hκ : ∀ h, (fun h => (shiftX (k := k) h, -shiftY (k := k) h)) (G h) =
      T (shiftX (k := k) h, -shiftY (k := k) h) := fun h => by
    simp only [hT, hG, coneEnd_apply, LinearMap.smul_apply, LinearMap.id_apply, map_neg,
      powerEnd_shiftX, powerEnd_shiftY]
    refine Prod.ext rfl ?_
    module
  have hμm := apply_pow_apply hμ m
  have hκm := apply_pow_apply
    (f := (shiftX (k := k) (H := H)).prod (-shiftY (k := k))) (F := G) (G := T) hκ m
  have hc : ∀ z, (G ^ m) z (0, 0) = (F ^ m) (z (0, 0)) := fun z =>
    apply_pow_apply (f := Finsupp.lapply (R := k) (0, 0)) (F := G) (G := F)
      (fun z => powerEnd_apply_zero F z 0) m z
  have hconst : ∀ v, (G ^ m) (Finsupp.single (0, 0) v) = Finsupp.single (0, 0) ((F ^ m) v) :=
    fun v => (apply_pow_apply (f := Finsupp.lsingle (R := k) (0, 0)) (F := F) (G := G)
      (fun v => by simp [hG, powerEnd_single]) m v).symm
  have hsingle : ∀ {a b : ℤ} {v : H}, v ∈ P a j b →
      Finsupp.single ((0, 0) : ℕ × ℕ) v ∈ lowPiece P (d + 1) a j b := fun {a b v} hv => by
    refine mem_lowPiece.mpr fun p q => ?_
    rw [Finsupp.single_apply]
    split_ifs with hpq
    · simp only [Prod.mk.injEq] at hpq
      obtain ⟨rfl, rfl⟩ := hpq
      exact ⟨by simpa using hv, fun h => absurd h (by omega)⟩
    · exact ⟨zero_mem _, fun _ => rfl⟩
  have h00 : ∀ {a b : ℤ} {z}, z ∈ lowPiece P (d + 1) a j b → z (0, 0) ∈ P a j b :=
    fun hz => by simpa using (mem_lowPiece.mp hz 0 0).1
  obtain ⟨-, hF₁, hF₂⟩ := h a j b m hw
  obtain ⟨hTm, hT₁, hT₂⟩ := ((ih d (Nat.lt_succ_self d)).doublet two_ne_zero
    (powerEnd_mem_lowPiece hFd)) a j (b - 1) m hw
  obtain ⟨-, -, hK₂⟩ := ih (d - 1) (by omega) a j (b - 2) m hw
  simp only [sub_add_cancel, show b - 1 - 1 = b - 2 by ring,
    show b - 1 - 2 * (m : ℤ) - 1 = b - 2 * m - 2 by ring,
    show b - 1 - 2 * (m : ℤ) + 1 = b - 2 * m by ring] at hTm hT₁ hT₂
  rw [show b - 2 - 2 * (m : ℤ) = b - 2 * m - 2 by ring] at hK₂
  refine ⟨fun z₁ h₁ z₂ h₂ heq => ?_, fun z' hz' => ?_⟩
  · rw [← sub_eq_zero]
    have hz : z₁ - z₂ ∈ lowPiece P (d + 1) a j b := sub_mem h₁ h₂
    have h0 := sub_eq_zero.mpr heq
    rw [← map_sub] at h0
    generalize z₁ - z₂ = z at hz h0
    have hz0 : z (0, 0) = 0 :=
      hF₁ (h00 hz) (zero_mem _) (by rw [← hc, h0, map_zero]; rfl)
    obtain ⟨t, ht, rfl⟩ := exists_shiftSum_eq hz hz0
    obtain ⟨h', hh', hht⟩ := exists_of_shiftSum_eq_zero (hTm ht) (by rw [hμm, h0])
    obtain ⟨h, hh, rfl⟩ := hK₂ hh'
    have hmem : (shiftX (k := k) h, -shiftY (k := k) h) ∈
        (lowPiece P d (a + 2) j (b - 2)).prod (lowPiece P d (a - 2) j b) := by
      rcases d with _ | d
      · rw [hbot hh]
        simp
      · exact ⟨shiftX_mem_lowPiece hh, neg_mem (by simpa using shiftY_mem_lowPiece hh)⟩
    rw [hT₁ ht hmem (by rw [← hht]; exact hκm h)]
    simp only [LinearMap.coprod_apply, map_neg, add_neg_eq_zero]
    simp only [Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
    rfl
  · obtain ⟨c, hc', hcc⟩ := hF₂ (h00 hz')
    obtain ⟨t', ht', hte⟩ := exists_shiftSum_eq (sub_mem hz' (hsingle (h00 hz'))) (by simp)
    obtain ⟨t, ht, rfl⟩ := hT₂ ht'
    refine ⟨Finsupp.single (0, 0) c + shiftSum (k := k) t,
      add_mem (hsingle hc') (shiftSum_mem_lowPiece ht), ?_⟩
    rw [map_add, hconst, hcc, ← hμm, hte, add_sub_cancel]

/-- A Lefschetz operator `F` on `H` gives the Lefschetz operator `F + 2 x ∂/∂y` on `H[x, y]`. -/
theorem isLefschetz_powerPiece (h : IsLefschetz F P γ)
    (hFd : ∀ a j b v, v ∈ P a j b → F v ∈ P (a + 4) j (b - 2)) :
    IsLefschetz (powerEnd F) (powerPiece P) γ := by
  intro a j b m hw
  refine ⟨fun z hz => pow_apply_mem (fun a j b v hv => powerEnd_mem_powerPiece hFd hv) m hz,
    fun z₁ h₁ z₂ h₂ heq => ?_, fun z' hz' => ?_⟩
  · obtain ⟨d₁, hd₁⟩ := exists_mem_lowPiece h₁
    obtain ⟨d₂, hd₂⟩ := exists_mem_lowPiece h₂
    exact (isLefschetz_lowPiece h hFd (max d₁ d₂) a j b m hw).injOn (hd₁ _ (le_max_left _ _))
      (hd₂ _ (le_max_right _ _)) heq
  · obtain ⟨d, hd⟩ := exists_mem_lowPiece hz'
    obtain ⟨z, hz, rfl⟩ := (isLefschetz_lowPiece h hFd d a j b m hw).surjOn (hd _ le_rfl)
    exact ⟨z, hz.1, rfl⟩

end Power

section Components

variable {k : Type} [Field k] [CharZero k] {H H' : Type*} [AddCommGroup H] [Module k H]
  [AddCommGroup H'] [Module k H'] {P : ℤ → ℤ → ℤ → Submodule k H}
  {P' : ℤ → ℤ → ℤ → Submodule k H'} {F : Module.End k H} {F' : Module.End k H'} {γ : ℤ}
  {ε : Type} [Fintype ε] [DecidableEq ε]

/-- A module that is the sum of the images of `H` under maps `β e (p, q)` with left inverses
`α e (p, q)`, the tridegrees being shifted by those of `x ^ p * y ^ q` and by `(-2 s, s, 0)` for
`s = dj e`, and on which `F'` acts by `F + 2 x ∂/∂y`, has the Lefschetz property of `H`. -/
theorem IsLefschetz.of_components (h : IsLefschetz F P γ)
    (hFd : ∀ a j b v, v ∈ P a j b → F v ∈ P (a + 4) j (b - 2)) (dj : ε → ℤ)
    (β : ε → ℕ × ℕ → H →ₗ[k] H') (α : ε → ℕ × ℕ → H' →ₗ[k] H)
    (hαβ : ∀ e i e' i' v, α e i (β e' i' v) = if e = e' ∧ i = i' then v else 0)
    (hspan : ∀ z : H', z ∈ ⨆ e, ⨆ i, LinearMap.range (β e i))
    (hβ : ∀ e (p q : ℕ) a j b v, v ∈ P a j b →
      β e (p, q) v ∈ P' (a + 2 * p - 2 * q - 2 * dj e) (j + dj e) (b + 2 * q))
    (hα : ∀ e (p q : ℕ) a j b z, z ∈ P' a j b →
      α e (p, q) z ∈ P (a - 2 * p + 2 * q + 2 * dj e) (j - dj e) (b - 2 * q))
    (hF : ∀ e p q v, F' (β e (p, q) v) =
      β e (p, q) (F v) + (2 * (q : k)) • β e (p + 1, q - 1) v) :
    IsLefschetz F' P' γ := by
  classical
  let Ψ : (ε → (ℕ × ℕ) →₀ H) →ₗ[k] H' :=
    ∑ e, Finsupp.lsum k (β e) ∘ₗ LinearMap.proj e
  have hΨ : ∀ e i v, Ψ (Pi.single e (Finsupp.single i v)) = β e i v := fun e i v => by
    simp only [Ψ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [Finset.sum_eq_single e] <;> simp +contextual [Pi.single_eq_of_ne]
  have hsurj : ∀ z, ∃ f, Ψ f = z := fun z => by
    have hz := hspan z
    rw [← LinearMap.mem_range]
    revert hz
    suffices ⨆ e, ⨆ i, LinearMap.range (β e i) ≤ LinearMap.range Ψ from fun hz => this hz
    exact iSup_le fun e => iSup_le fun i => by rintro _ ⟨v, rfl⟩; exact ⟨_, hΨ e i v⟩
  have hcoef : ∀ f e i, α e i (Ψ f) = f e i := fun f e i => by
    simp only [Ψ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum,
      Finsupp.lsum_apply, Finsupp.sum, hαβ]
    rw [Finset.sum_eq_single e]
    · simp +contextual [eq_comm]
    · exact fun e' _ he' => Finset.sum_eq_zero fun i' _ => if_neg fun h => he' h.1.symm
    · simp
  have hG : ∀ f, Ψ (fun e => powerEnd F (f e)) = F' (Ψ f) := fun f => by
    simp only [Ψ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    generalize f e = g
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g g' hg hg' => simp only [map_add, hg, hg']
    | single pq v =>
      obtain ⟨p, q⟩ := pq
      simp only [powerEnd_single, map_add, map_smul, Finsupp.lsum_single, hF]
  have hGm : ∀ (m : ℕ) f, Ψ (fun e => (powerEnd F ^ m) (f e)) = (F' ^ m) (Ψ f) := by
    intro m
    induction m with
    | zero => exact fun f => rfl
    | succ m ih =>
      intro f
      simp only [pow_succ', Module.End.mul_apply]
      rw [hG, ih]
  have hmem : ∀ {a j b : ℤ} {f},
      (∀ e, f e ∈ powerPiece P (a + 2 * dj e) (j - dj e) b) → Ψ f ∈ P' a j b :=
    fun {a j b f} hf => by
      simp only [Ψ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        Finsupp.lsum_apply, Finsupp.sum]
      refine sum_mem fun e _ => sum_mem fun ⟨p, q⟩ _ => ?_
      have := hβ e p q _ _ _ _ (mem_powerPiece.mp (hf e) p q)
      rwa [show a + 2 * dj e - 2 * (p : ℤ) + 2 * q + 2 * p - 2 * q - 2 * dj e = a by ring,
        sub_add_cancel, sub_add_cancel] at this
  have hpiece : ∀ {a j b : ℤ} {f}, Ψ f ∈ P' a j b →
      ∀ e, f e ∈ powerPiece P (a + 2 * dj e) (j - dj e) b := fun {a j b f} hf e =>
    mem_powerPiece.mpr fun p q => by
      rw [← hcoef, show a + 2 * dj e - 2 * (p : ℤ) + 2 * q = a - 2 * p + 2 * q + 2 * dj e by ring]
      exact hα e p q a j b _ hf
  intro a j b m hw
  have hL := fun e => isLefschetz_powerPiece h hFd (a + 2 * dj e) (j - dj e) b m (by linarith)
  have hsh : ∀ e, a + 2 * dj e + 4 * (m : ℤ) = a + 4 * m + 2 * dj e := fun e => by ring
  refine ⟨fun z hz => ?_, fun z₁ h₁ z₂ h₂ heq => ?_, fun z' hz' => ?_⟩
  · obtain ⟨f, rfl⟩ := hsurj z
    rw [← hGm, SetLike.mem_coe]
    exact hmem fun e => by rw [← hsh]; exact (hL e).mapsTo (hpiece hz e)
  · obtain ⟨f₁, rfl⟩ := hsurj z₁
    obtain ⟨f₂, rfl⟩ := hsurj z₂
    refine congrArg Ψ (funext fun e => (hL e).injOn (hpiece h₁ e) (hpiece h₂ e) ?_)
    refine Finsupp.ext fun i => ?_
    have := congrArg (α e i) heq
    rwa [← hGm, ← hGm, hcoef, hcoef] at this
  · obtain ⟨f', rfl⟩ := hsurj z'
    have hf : ∀ e, ∃ g ∈ powerPiece P (a + 2 * dj e) (j - dj e) b,
        (powerEnd F ^ m) g = f' e := fun e =>
      (hL e).surjOn (by rw [SetLike.mem_coe, hsh]; exact hpiece hz' e)
    choose f hf hfe using hf
    exact ⟨Ψ f, hmem hf, (hGm m f).symm.trans (congrArg Ψ (funext hfe))⟩

end Components

end Soergel
