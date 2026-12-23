/-
The radical layers of the objects of the quantum group, and central idempotents.
-/
import Canon.Lemmas.StatementNotions.SmallHopf.Commutators
import Canon.Lemmas.StatementNotions.SmallHopf.DerivationRadical
import Canon.Lemmas.StatementNotions.SmallHopf.IdealImage

/-!
# Radical layers and central idempotents

The commutators with the operators of the quantum group are derivations of the small quantum group.
Derivations keep the powers of its radical and kill its central idempotents. So the powers of the
radical take every object to subobjects, and the central idempotents are morphisms.

* `StatementNotions.SmallHopf.mem_idealImage_jacobson`: the radical layers are subobjects.
* `StatementNotions.SmallHopf.exists_hom_eq_rep`: central idempotents are morphisms.
-/

open QuantumGroup

namespace StatementNotions.SmallHopf

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} [hq : Fact (G.IsFrobeniusOrder q)]

/-- The commutator with a family of operators is a derivation. -/
private theorem leibniz {X : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V}
    {D : SmallHopf G q →ₗ[ℂ] SmallHopf G q}
    (hD : ∀ (V : FreeLusztigRep G ℂ q) h, rep V (D h) = X V * rep V h - rep V h * X V)
    (a b : SmallHopf G q) : D (a * b) = D a * b + a * D b := by
  obtain ⟨P, hP⟩ := exists_injective_rep hq.1
  refine hP ?_
  rw [map_add, map_mul (rep P), map_mul (rep P), hD, hD, hD, map_mul (rep P)]
  noncomm_ring

/-- The operators of a derivation keep the radical layers. -/
private theorem apply_mem_layer {X : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V}
    (hX : ∃ D : SmallHopf G q →ₗ[ℂ] SmallHopf G q, ∀ (V : FreeLusztigRep G ℂ q) h,
      rep V (D h) = X V * rep V h - rep V h * X V) (V : FreeLusztigRep G ℂ q) (i : ℕ) {w : V.obj.V}
    (hw : w ∈ idealImage (rep V) (Ring.jacobson (SmallHopf G q) ^ i)) :
    X V w ∈ idealImage (rep V) (Ring.jacobson (SmallHopf G q) ^ i) := by
  obtain ⟨D, hD⟩ := hX
  have h (i : ℕ) : ∀ a ∈ Ring.jacobson (SmallHopf G q) ^ i,
      D a ∈ Ring.jacobson (SmallHopf G q) ^ i := by
    induction i with
    | zero =>
      intro a _
      rw [Submodule.pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    | succ i ih =>
      intro a ha
      rw [Submodule.pow_succ] at ha ⊢
      refine Submodule.smul_induction_on ha (fun a ha b hb => ?_) fun a b ha hb => ?_
      · rw [smul_eq_mul, leibniz hD]
        exact add_mem (Ideal.mul_mem_mul (ih a ha) hb)
          (Ideal.mul_mem_mul ha (mem_jacobson_of_leibniz D (leibniz hD) hb))
      · rw [map_add]
        exact add_mem ha hb
  refine (idealImage_le (P := (idealImage (rep V) _).comap (X V))).2 (fun a ha v => ?_) hw
  have h1 : X V (rep V a v) = rep V (D a) v + rep V a (X V v) := by
    rw [hD, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, sub_add_cancel]
  rw [Submodule.mem_comap, h1]
  exact add_mem (apply_mem_idealImage (h i a ha) v) (apply_mem_idealImage ha _)

/-- **The radical layers are subobjects**. -/
theorem mem_idealImage_jacobson (V : FreeLusztigRep G ℂ q) (i : ℕ) {w : V.obj.V}
    (hw : w ∈ idealImage (rep V) (Ring.jacobson (SmallHopf G q) ^ i)) :
    (∀ a, V.obj.ρ a w ∈ idealImage (rep V) (Ring.jacobson (SmallHopf G q) ^ i)) ∧
      ∀ x, V.obj.proj x w ∈ idealImage (rep V) (Ring.jacobson (SmallHopf G q) ^ i) := by
  obtain ⟨hE, hF, hμ⟩ := exists_commutator (G := G) (q := q)
  refine mem_of_generators _ (fun h w hw => ?_) (fun j _ => apply_mem_layer (hE j) V i)
    (fun j _ => apply_mem_layer (hF j) V i) (fun μ _ => apply_mem_layer (hμ μ) V i) hw
  refine (idealImage_le (P := (idealImage (rep V) _).comap (rep V h))).2 (fun a ha v => ?_) hw
  rw [Submodule.mem_comap, ← Module.End.mul_apply, ← map_mul]
  exact apply_mem_idealImage (Ideal.mul_mem_left _ h ha) v

/-- **Central idempotents are morphisms.** -/
theorem exists_hom_eq_rep {e : SmallHopf G q} (he : e * e = e) (hc : ∀ h, e * h = h * e)
    (V : FreeLusztigRep G ℂ q) : ∃ f : V ⟶ V, f.hom.1 = rep V e := by
  have h {X : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V}
      (hX : ∃ D : SmallHopf G q →ₗ[ℂ] SmallHopf G q, ∀ (V : FreeLusztigRep G ℂ q) h,
        rep V (D h) = X V * rep V h - rep V h * X V) : Commute (rep V e) (X V) := by
    obtain ⟨D, hD⟩ := hX
    have h1 : D e = D e * e + e * D e := by rw [← leibniz hD, he]
    have h2 : e * D e = 0 := by
      have h3 := congrArg (e * ·) h1
      simp only [mul_add] at h3
      rw [← hc (D e), ← mul_assoc, he] at h3
      exact left_eq_add.1 h3
    have h3 := hD V e
    rw [h1, ← hc (D e), h2, add_zero, map_zero, eq_comm, sub_eq_zero] at h3
    exact h3.symm
  obtain ⟨hE, hF, hμ⟩ := exists_commutator (G := G) (q := q)
  have hf (T : Module.End ℂ V.obj.V) : Commute (rep V e) T ↔
      LinearMap.range (rep V e) ∈ Module.End.invtSubmodule T ∧
        LinearMap.ker (rep V e) ∈ Module.End.invtSubmodule T :=
    LinearMap.IsIdempotentElem.commute_iff ((map_mul _ _ _).symm.trans (congrArg _ he))
  have hh (h : SmallHopf G q) : Commute (rep V e) (rep V h) := by
    rw [commute_iff_eq, ← map_mul, hc, map_mul]
  have h1 {w : V.obj.V} (hw : w ∈ LinearMap.range (rep V e)) := mem_of_generators _
    (fun a _ => @((hf _).1 (hh a)).1 _) (fun i _ => @((hf _).1 (h (hE i))).1 _)
    (fun i _ => @((hf _).1 (h (hF i))).1 _) (fun μ _ => @((hf _).1 (h (hμ μ))).1 _) hw
  have h2 {w : V.obj.V} (hw : w ∈ LinearMap.ker (rep V e)) := mem_of_generators _
    (fun a _ => @((hf _).1 (hh a)).2 _) (fun i _ => @((hf _).1 (h (hE i))).2 _)
    (fun i _ => @((hf _).1 (h (hF i))).2 _) (fun μ _ => @((hf _).1 (h (hμ μ))).2 _) hw
  refine ⟨CategoryTheory.ObjectProperty.homMk ⟨rep V e, fun a =>
    (hf _).2 ⟨fun w hw => (h1 hw).1 a, fun w hw => (h2 hw).1 a⟩, fun x v hv => ?_⟩, rfl⟩
  have h3 := LinearMap.congr_fun
    ((hf (V.obj.proj x)).2 ⟨fun w hw => (h1 hw).2 x, fun w hw => (h2 hw).2 x⟩) v
  rw [Module.End.mul_apply, V.obj.proj_of_mem hv] at h3
  rw [h3]
  exact V.obj.proj_mem x _

end StatementNotions.SmallHopf
