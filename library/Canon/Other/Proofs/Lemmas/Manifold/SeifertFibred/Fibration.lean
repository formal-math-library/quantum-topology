import Canon.Other.Proofs.Manifold.SeifertFibration

/-!
# Fibred solid tori and a criterion for Seifert fibrations

The fibres of a fibred solid torus are the orbits of a circle action; each is a circle, and a
partition covered by fibred solid tori is a Seifert fibration.
-/

noncomputable section

open Set Topology

namespace Canon

variable {p : ℤ} {q : ℕ}

lemma coe_rotateDisc (u : Circle) (w : ClosedDisc) : ((rotateDisc u w : ClosedDisc) : ℂ) = u * w :=
  rfl

lemma rotateDisc_mul (u v : Circle) (w : ClosedDisc) :
    rotateDisc (u * v) w = rotateDisc u (rotateDisc v w) :=
  Subtype.ext (by simp [coe_rotateDisc, mul_assoc])

lemma rotateDisc_one (w : ClosedDisc) : rotateDisc 1 w = w :=
  Subtype.ext (by simp [coe_rotateDisc])

lemma continuous_rotateDisc : Continuous fun p : Circle × ClosedDisc => rotateDisc p.1 p.2 :=
  Continuous.subtype_mk (by fun_prop) _

lemma mem_fibredSolidTorusFiber {x y : SolidTorus} :
    y ∈ fibredSolidTorusFiber p q x ↔
      ∃ u : Circle, u ^ q * x.1 = y.1 ∧ rotateDisc (u ^ (-p)) x.2 = y.2 := by
  simp [fibredSolidTorusFiber, Prod.ext_iff]

lemma self_mem_fibredSolidTorusFiber (x : SolidTorus) : x ∈ fibredSolidTorusFiber p q x :=
  mem_fibredSolidTorusFiber.2 ⟨1, by simp, by simp [rotateDisc_one]⟩

lemma fibredSolidTorusFiber_eq_of_mem {x y : SolidTorus}
    (h : y ∈ fibredSolidTorusFiber p q x) :
    fibredSolidTorusFiber p q y = fibredSolidTorusFiber p q x := by
  obtain ⟨u, h₁, h₂⟩ := mem_fibredSolidTorusFiber.1 h
  ext z
  rw [mem_fibredSolidTorusFiber, mem_fibredSolidTorusFiber]
  constructor
  · rintro ⟨v, e₁, e₂⟩
    exact ⟨v * u, by rw [mul_pow, mul_assoc, h₁, e₁],
      by rw [mul_zpow, rotateDisc_mul, h₂, e₂]⟩
  · rintro ⟨v, e₁, e₂⟩
    refine ⟨v * u⁻¹, ?_, ?_⟩
    · rw [← h₁, ← mul_assoc, ← mul_pow, inv_mul_cancel_right, e₁]
    · rw [← h₂, ← rotateDisc_mul, ← mul_zpow, inv_mul_cancel_right, e₂]

/-- The fibres of a fibred solid torus partition it. -/
lemma isPartition_fibredSolidTorusFiber (p : ℤ) (q : ℕ) :
    Setoid.IsPartition (range (fibredSolidTorusFiber p q)) := by
  refine ⟨?_, fun x => ⟨_, ⟨⟨x, rfl⟩, self_mem_fibredSolidTorusFiber x⟩, ?_⟩⟩
  · rintro ⟨x, hx⟩
    exact (hx ▸ self_mem_fibredSolidTorusFiber x : x ∈ (∅ : Set SolidTorus))
  · rintro C ⟨⟨y, rfl⟩, hy⟩
    exact (fibredSolidTorusFiber_eq_of_mem hy).symm

lemma exists_pow_eq_circle (hq : 0 < q) (z : Circle) : ∃ u : Circle, u ^ q = z := by
  refine ⟨Circle.exp (Complex.arg z / q), Subtype.ext ?_⟩
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  calc ((Circle.exp (Complex.arg z / q)) ^ q : Circle).1
      = Complex.exp ((Complex.arg z / q : ℝ) * Complex.I) ^ q := by simp [Circle.coe_exp]
    _ = Complex.exp ((Complex.arg z : ℝ) * Complex.I) := by
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; field_simp
    _ = z := by simpa [Circle.norm_coe] using Complex.norm_mul_exp_arg_mul_I (z : ℂ)

/-- The exceptional fibre is the whole core circle. -/
lemma fibredSolidTorusFiber_core (hq : 0 < q) (z : Circle) :
    fibredSolidTorusFiber p q (SolidTorus.core z) = range SolidTorus.core := by
  ext y
  rw [mem_fibredSolidTorusFiber]
  constructor
  · rintro ⟨u, -, h⟩
    exact ⟨y.1, Prod.ext rfl (h ▸ Subtype.ext (by simp [coe_rotateDisc, SolidTorus.core]))⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨u, hu⟩ := exists_pow_eq_circle hq (t * z⁻¹)
    exact ⟨u, by simp [SolidTorus.core, hu],
      Subtype.ext (by simp [coe_rotateDisc, SolidTorus.core])⟩

/-- Every fibre of a fibred solid torus of coprime type is a circle. -/
theorem nonempty_fibredSolidTorusFiber_homeomorph_circle (hq : 0 < q)
    (hpq : IsCoprime p (q : ℤ)) (x : SolidTorus) :
    Nonempty (fibredSolidTorusFiber p q x ≃ₜ Circle) := by
  by_cases hw : (x.2 : ℂ) = 0
  · have hx : x = SolidTorus.core x.1 := Prod.ext rfl (Subtype.ext hw)
    rw [hx, fibredSolidTorusFiber_core hq]
    have hc : Continuous SolidTorus.core := continuous_id.prodMk continuous_const
    exact ⟨((hc.isClosedEmbedding fun a b h => congrArg Prod.fst h).isEmbedding.toHomeomorph).symm⟩
  · let f : Circle → SolidTorus := fun u => (u ^ q * x.1, rotateDisc (u ^ (-p)) x.2)
    have hf : Continuous f :=
      ((continuous_pow q).mul continuous_const).prodMk
        (continuous_rotateDisc.comp ((continuous_zpow (-p)).prodMk continuous_const))
    have hi : Function.Injective f := by
      intro u v h
      have h₁ : u ^ (q : ℤ) = v ^ (q : ℤ) := by
        simpa using mul_right_cancel (congrArg Prod.fst h)
      have h₂ : u ^ p = v ^ p := by
        have h₃ : ((u ^ (-p) : Circle) : ℂ) * x.2 = ((v ^ (-p) : Circle) : ℂ) * x.2 :=
          congrArg (fun y : SolidTorus => (y.2 : ℂ)) h
        have h₄ : u ^ (-p) = v ^ (-p) := Circle.ext (mul_right_cancel₀ hw h₃)
        simpa using h₄
      obtain ⟨a, b, hab⟩ := hpq
      calc u = u ^ (a * p + b * q) := by rw [hab, zpow_one]
        _ = v ^ (a * p + b * q) := by
          rw [zpow_add, zpow_add, zpow_mul', zpow_mul', zpow_mul', zpow_mul', h₁, h₂]
        _ = v := by rw [hab, zpow_one]
    exact ⟨((hf.isClosedEmbedding hi).isEmbedding.toHomeomorph).symm⟩

variable {M : Type*} [TopologicalSpace M] {F : Set (Set M)}

/-- A partition covered by fibred solid tori consists of circles, so is a Seifert fibration. -/
theorem isSeifertFibration_of_charts (hF : Setoid.IsPartition F)
    (h : ∀ C ∈ F, ∃ (p : ℤ) (q : ℕ) (φ : SolidTorus → M), 0 < q ∧ IsCoprime p (q : ℤ) ∧
      IsEmbedding φ ∧ range φ ∈ 𝓝ˢ C ∧ ∀ x, φ '' fibredSolidTorusFiber p q x ∈ F) :
    IsSeifertFibration F := by
  refine ⟨hF, fun C hC => ?_, h⟩
  obtain ⟨p, q, φ, hq, hpq, hφ, hnhd, hfib⟩ := h C hC
  obtain ⟨c, hc⟩ : C.Nonempty := Setoid.nonempty_of_mem_partition hF hC
  obtain ⟨y, hy⟩ : c ∈ range φ := subset_of_mem_nhdsSet hnhd hc
  have hCy : C = φ '' fibredSolidTorusFiber p q y :=
    (hF.2 c).unique ⟨hC, hc⟩ ⟨hfib y, y, self_mem_fibredSolidTorusFiber y, hy⟩
  obtain ⟨e⟩ := nonempty_fibredSolidTorusFiber_homeomorph_circle hq hpq y
  exact ⟨((Homeomorph.setCongr hCy).trans (hφ.homeomorphImage _).symm).trans e⟩

/-- The fibred solid torus of coprime type is Seifert fibred. -/
theorem isSeifertFibration_fibredSolidTorus (hq : 0 < q) (hpq : IsCoprime p (q : ℤ)) :
    IsSeifertFibration (range (fibredSolidTorusFiber p q)) := by
  refine isSeifertFibration_of_charts (isPartition_fibredSolidTorusFiber p q) fun C _ =>
    ⟨p, q, id, hq, hpq, IsEmbedding.id, by simp, fun x => by simp⟩

end Canon
