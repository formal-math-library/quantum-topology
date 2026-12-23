import Canon.Other.Proofs.DiagramAlgebra.KLR.ConcatGrading
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Spanning
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Placement

/-!
# Side-by-side placement of Stendhal diagrams

Putting a diagram with red labels `Λ ∘ castAdd` to the left of one with labels `Λ ∘ natAdd` gives
a multiplicative map `T̃(ν) ⊗ T̃(ν') → T̃(ν + ν')`, which descends to `T(ν) ⊗ T̃(ν') → T(ν + ν')`
because a violated left factor gives a violated diagram.

## Main definitions

* `Canon.TensorProductAlgebra.juxtapose`: the map `T(ν) ⊗ T̃(ν') → T(ν + ν')`.
* `Canon.TensorProductAlgebra.appendBlack`: KLR diagrams to the right of `T^lam`.
* `Canon.TensorProductAlgebra.appendRed`: one red strand to the right of `T^lam`.
-/

noncomputable section

namespace Canon

universe u v

open KLR (KLRAlgebra)
open scoped TensorProduct

variable {I : Type u}

namespace Stendhal

variable {ν ν' : I →₀ ℕ} {ℓ m : ℕ}

namespace Triple

/-- The strands of `w` followed by those of `z`. -/
def append (w : Triple ν ℓ) (z : Triple ν' m) : Triple (ν + ν') (ℓ + m) :=
  ⟨w.1 ++ z.1, by
    rw [← Multiset.coe_add, w.2, z.2, map_add, Multiset.map_add, Multiset.replicate_add]
    abel⟩

/-- The strands of a juxtaposition. -/
@[simp] lemma append_val (w : Triple ν ℓ) (z : Triple ν' m) : (w.append z).1 = w.1 ++ z.1 := rfl

/-- A juxtaposition determines both triples. -/
lemma append_injective {w w' : Triple ν ℓ} {z z' : Triple ν' m}
    (h : w.append z = w'.append z') : w = w' ∧ z = z' := by
  obtain ⟨h1, h2⟩ := List.append_inj (congrArg Triple.val h) (by simp)
  exact ⟨Triple.ext h1, Triple.ext h2⟩

/-- A violated triple stays violated with strands on its right. -/
lemma IsViolated.append_right {w : Triple ν ℓ} (h : w.IsViolated) (z : Triple ν' m) :
    (w.append z).IsViolated := by
  obtain ⟨i, l, hl⟩ := h
  exact ⟨i, l ++ z.1, by simp [hl]⟩

/-- The triple without red strands of a colour sequence. -/
def ofSeq (s : KLR.Seq ν) : Triple ν 0 :=
  ⟨s.1.map some, by simp [← Multiset.map_coe, s.2]⟩

/-- The strands of a colour sequence. -/
@[simp] lemma ofSeq_val (s : KLR.Seq ν) : (ofSeq s).1 = s.1.map some := rfl

/-- Triples without red strands are colour sequences. -/
lemma ofSeq_bijective : Function.Bijective (ofSeq (ν := ν)) := by
  refine ⟨fun s t h => KLR.Seq.ext ?_, fun w => ?_⟩
  · exact List.map_injective_iff.2 (Option.some_injective _) (congrArg Triple.val h)
  · obtain ⟨l, hl⟩ : ∃ l : List I, w.1 = l.map some := by
      refine ⟨w.1.filterMap id, ?_⟩
      have hall : ∀ p ∈ w.1, ∃ i, p = some i := fun p hp => by
        rw [← Multiset.mem_coe, w.2] at hp
        simp only [Multiset.replicate_zero, add_zero, Multiset.mem_map] at hp
        obtain ⟨i, -, rfl⟩ := hp
        exact ⟨i, rfl⟩
      revert hall
      induction w.1 with
      | nil => simp
      | cons p l ih =>
        intro hall
        obtain ⟨i, rfl⟩ := hall p List.mem_cons_self
        simpa using ih fun q hq => hall q (List.mem_cons_of_mem _ hq)
    refine ⟨⟨l, Multiset.map_injective (Option.some_injective _) ?_⟩, Triple.ext hl.symm⟩
    have h := w.2
    rw [hl, Multiset.replicate_zero, add_zero] at h
    simpa using h

/-- Swaps of triples without red strands are those of colour sequences. -/
lemma ofSeq_swap (s : KLR.Seq ν) {a : ℕ} (h : a + 1 < KLR.size ν) :
    (ofSeq s).swap a = ofSeq (s.swap a) := by
  obtain ⟨l₁, l₂, i, j, hs, rfl⟩ := s.exists_split₂ h
  refine Triple.ext ?_
  rw [swap_val_append (l₁ := l₁.map some) (l₂ := l₂.map some) (p := some i) (q := some j)
    (by simp [hs]) (by simp), ofSeq_val, KLR.Seq.swap_val_append hs rfl]
  simp

end Triple

variable (Λ : Fin (ℓ + m) → I → ℕ) (ν ν')

/-- Triples with the first red labels, followed by those with the others. -/
def Placement.left : Placement (fun a => Λ (Fin.castAdd m a)) Λ ν (ν + ν') where
  Context := Triple ν' m
  pre _ := []
  post z := z.1
  offset := 0
  length_pre _ := rfl
  place z w := w.append z
  val_place _ _ := rfl
  place_inj _ _ _ _ h := ⟨(Triple.append_injective h).2, (Triple.append_injective h).1⟩
  label _ j := funext fun i => by
    rw [redCount_nil, zero_add]
    exact redValue_fin (lam := Λ) (m' := Fin.castAdd m j) rfl i

/-- Placing on the left keeps violated triples violated. -/
lemma Placement.left_isViolated (z : (Placement.left ν ν' Λ).Context) (w : Triple ν ℓ)
    (hw : w.IsViolated) : ((Placement.left ν ν' Λ).place z w).IsViolated :=
  hw.append_right z

/-- Triples with the last red labels, preceded by those with the others. -/
def Placement.right : Placement (fun b => Λ (Fin.natAdd ℓ b)) Λ ν' (ν + ν') where
  Context := Triple ν ℓ
  pre w := w.1
  post _ := []
  offset := KLR.size ν + ℓ
  length_pre w := w.length_eq
  place w z := w.append z
  val_place _ _ := by simp
  place_inj _ _ _ _ h := Triple.append_injective h
  label w j := funext fun i => by
    rw [w.redCount_eq]
    exact redValue_fin (lam := Λ) (m' := Fin.natAdd ℓ j) rfl i

/-- Triples followed by one more red strand. -/
def Placement.lastRed (lam : Fin (ℓ + 1) → I → ℕ) : Placement (Fin.init lam) lam ν ν where
  Context := PUnit
  pre _ := []
  post _ := [none]
  offset := 0
  length_pre _ := rfl
  place _ w := ⟨w.1 ++ [none], by
    rw [← Multiset.coe_add, w.2, Multiset.replicate_add, add_assoc]; rfl⟩
  val_place _ _ := rfl
  place_inj _ _ _ _ h := ⟨rfl, Triple.ext (List.append_left_injective _ (congrArg Triple.val h))⟩
  label _ j := funext fun i => by
    rw [redCount_nil, zero_add]
    exact redValue_fin (lam := lam) (m' := j.castSucc) rfl i

variable {k : Type v} [CommRing k] {D : CartanDatum I} (P : KLRParameters D k)

open StendhalAlgebra (e x tau)

/-- Both placements have the same unit. -/
lemma Placement.unit_left_eq_unit_right :
    (Placement.left ν ν' Λ).unit P = (Placement.right ν ν' Λ).unit P := Finset.sum_comm

/-- Idempotents placed side by side give that of the juxtaposed triple. -/
lemma Placement.idem_left_mul_idem_right (w : Triple ν ℓ) (z : Triple ν' m) :
    (Placement.left ν ν' Λ).idem P w * (Placement.right ν ν' Λ).idem P z =
        e P Λ (w.append z) ∧
      (Placement.right ν ν' Λ).idem P z * (Placement.left ν ν' Λ).idem P w =
        e P Λ (w.append z) := by
  constructor <;>
  · simp only [Placement.idem, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_eq_single_of_mem _ (Finset.mem_univ _), Finset.sum_eq_single_of_mem _
      (Finset.mem_univ _)]
    · exact StendhalAlgebra.e_mul_self P Λ _
    · exact fun _ _ h => StendhalAlgebra.e_mul_of_ne P Λ fun he => h (by
        first
          | exact (Triple.append_injective he).1 | exact (Triple.append_injective he).1.symm
          | exact (Triple.append_injective he).2)
    · exact fun _ _ h => Finset.sum_eq_zero fun _ _ =>
        StendhalAlgebra.e_mul_of_ne P Λ fun he => h (by
          first
            | exact (Triple.append_injective he).1 | exact (Triple.append_injective he).1.symm
            | exact (Triple.append_injective he).2 | exact (Triple.append_injective he).2.symm)

end Stendhal

namespace StendhalAlgebra

open Stendhal

variable {k : Type v} [CommRing k] {D : CartanDatum I} (P : KLRParameters D k) {ℓ m : ℕ}
  (Λ : Fin (ℓ + m) → I → ℕ) (ν ν' : I →₀ ℕ)

/-- Diagrams placed on the two sides commute. -/
lemma commute_left_right (a : StendhalAlgebra P (fun a => Λ (Fin.castAdd m a)) ν)
    (b : StendhalAlgebra P (fun b => Λ (Fin.natAdd ℓ b)) ν') :
    Commute ((Placement.left ν ν' Λ).hom P a) ((Placement.right ν ν' Λ).hom P b) := by
  set L := Placement.left ν ν' Λ
  set R := Placement.right ν ν' Λ
  have hu : L.unit P = R.unit P := Placement.unit_left_eq_unit_right ν ν' Λ P
  have hLE : ∀ (X : StendhalAlgebra P Λ (ν + ν')) (b : StendhalAlgebra P _ ν'),
      Commute X (R.hom P b) → Commute (X * L.unit P) (R.hom P b) := fun X b hX =>
    hX.mul_left (by
      rw [Commute, SemiconjBy, hu, ← R.hom_one, ← map_mul, ← map_mul, one_mul, mul_one])
  have hRE : ∀ (Y : StendhalAlgebra P Λ (ν + ν')) (a : StendhalAlgebra P _ ν),
      Commute (L.hom P a) Y → Commute (L.hom P a) (Y * R.unit P) := fun Y a hY =>
    hY.mul_right (by
      rw [Commute, SemiconjBy, ← hu, ← L.hom_one, ← map_mul, ← map_mul, one_mul, mul_one])
  have hxL : ∀ (c : ℕ) w, Commute (L.idem P w) (x P Λ (ν + ν') c) := fun c w =>
    (L.x_mul_idem P c w).symm
  have hxR : ∀ (c : ℕ) z, Commute (x P Λ (ν + ν') c) (R.idem P z) := fun c z => R.x_mul_idem P c z
  have htR : ∀ (c : ℕ), c + 1 < KLR.size ν + ℓ → ∀ z,
      Commute (tau P Λ (ν + ν') c) (R.idem P z) := fun c hc z => by
    simp only [Commute, SemiconjBy, Placement.idem, Finset.mul_sum, Finset.sum_mul,
      StendhalAlgebra.tau_mul_e]
    refine Fintype.sum_bijective (fun w : Triple ν ℓ => w.swap c)
      (Function.Involutive.bijective fun w : Triple ν ℓ => Triple.swap_swap w c) _ _ fun w => ?_
    have := L.place_swap z w (a := c) hc
    simp only [L, Placement.left, zero_add] at this
    exact congrArg (e P Λ · * _) this
  have htL : ∀ (c : ℕ), c + 1 < KLR.size ν' + m → ∀ w,
      Commute (L.idem P w) (tau P Λ (ν + ν') (KLR.size ν + ℓ + c)) := fun c hc w => by
    refine Commute.symm ?_
    simp only [Commute, SemiconjBy, Placement.idem, Finset.mul_sum, Finset.sum_mul,
      StendhalAlgebra.tau_mul_e]
    refine Fintype.sum_bijective (fun z : Triple ν' m => z.swap c)
      (Function.Involutive.bijective fun z : Triple ν' m => Triple.swap_swap z c) _ _ fun z => ?_
    exact congrArg (e P Λ · * _) (R.place_swap w z (a := c) hc)
  induction a using StendhalAlgebra.induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, L.hom_one, hu, ← R.hom_one]
    exact Commute.smul_left (by rw [Commute, SemiconjBy, ← map_mul, ← map_mul, one_mul, mul_one]) r
  | add a a' ha ha' => rw [map_add]; exact ha.add_left ha'
  | mul a a' ha ha' => rw [map_mul]; exact ha.mul_left ha'
  | e w =>
    induction b using StendhalAlgebra.induction with
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one, map_smul, R.hom_one, ← hu, ← L.hom_one]
      exact Commute.smul_right
        (by rw [Commute, SemiconjBy, ← map_mul, ← map_mul, one_mul, mul_one]) r
    | add b b' hb hb' => rw [map_add]; exact hb.add_right hb'
    | mul b b' hb hb' => rw [map_mul]; exact hb.mul_right hb'
    | e z =>
      rw [L.hom_e, R.hom_e, Commute, SemiconjBy,
        (Placement.idem_left_mul_idem_right ν ν' Λ P w z).1,
        (Placement.idem_left_mul_idem_right ν ν' Λ P w z).2]
    | x c =>
      rcases lt_or_ge c (KLR.size ν' + m) with h | h
      · rw [R.hom_x P h]
        refine hRE _ _ ?_
        rw [L.hom_e]
        exact hxL _ w
      · simp [StendhalAlgebra.x_out P _ h]
    | tau c =>
      rcases lt_or_ge (c + 1) (KLR.size ν' + m) with h | h
      · rw [R.hom_tau P h]
        refine hRE _ _ ?_
        rw [L.hom_e]
        exact htL c h w
      · simp [StendhalAlgebra.tau_out P _ h]
  | x c =>
    rcases lt_or_ge c (KLR.size ν + ℓ) with h | h
    swap
    · simp [StendhalAlgebra.x_out P _ h]
    rw [L.hom_x P h]
    refine hLE _ _ ?_
    simp only [L, Placement.left, zero_add]
    induction b using StendhalAlgebra.induction with
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one, map_smul, R.hom_one, ← R.sum_idem]
      exact Commute.smul_right (Commute.sum_right _ _ _ fun z _ => hxR c z) r
    | add b b' hb hb' => rw [map_add]; exact hb.add_right hb'
    | mul b b' hb hb' => rw [map_mul]; exact hb.mul_right hb'
    | e z => rw [R.hom_e]; exact hxR c z
    | x c' =>
      rcases lt_or_ge c' (KLR.size ν' + m) with h' | h'
      · rw [R.hom_x P h', ← R.sum_idem]
        exact (show Commute _ _ from StendhalAlgebra.x_mul_x P Λ _ _).mul_right
          (Commute.sum_right _ _ _ fun z _ => hxR c z)
      · simp [StendhalAlgebra.x_out P _ h']
    | tau c' =>
      rcases lt_or_ge (c' + 1) (KLR.size ν' + m) with h' | h'
      · rw [R.hom_tau P h', ← R.sum_idem]
        exact (show Commute _ _ from (StendhalAlgebra.tau_mul_x P Λ
          (by simp [R, Placement.right]; omega) (by simp [R, Placement.right]; omega)).symm).mul_right
          (Commute.sum_right _ _ _ fun z _ => hxR c z)
      · simp [StendhalAlgebra.tau_out P _ h']
  | tau c =>
    rcases lt_or_ge (c + 1) (KLR.size ν + ℓ) with h | h
    swap
    · simp [StendhalAlgebra.tau_out P _ h]
    rw [L.hom_tau P h]
    refine hLE _ _ ?_
    simp only [L, Placement.left, zero_add]
    induction b using StendhalAlgebra.induction with
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one, map_smul, R.hom_one, ← R.sum_idem]
      exact Commute.smul_right (Commute.sum_right _ _ _ fun z _ => htR c h z) r
    | add b b' hb hb' => rw [map_add]; exact hb.add_right hb'
    | mul b b' hb hb' => rw [map_mul]; exact hb.mul_right hb'
    | e z => rw [R.hom_e]; exact htR c h z
    | x c' =>
      rcases lt_or_ge c' (KLR.size ν' + m) with h' | h'
      · rw [R.hom_x P h', ← R.sum_idem]
        exact (show Commute _ _ from StendhalAlgebra.tau_mul_x P Λ
          (by simp [R, Placement.right]; omega) (by simp [R, Placement.right]; omega)).mul_right
          (Commute.sum_right _ _ _ fun z _ => htR c h z)
      · simp [StendhalAlgebra.x_out P _ h']
    | tau c' =>
      rcases lt_or_ge (c' + 1) (KLR.size ν' + m) with h' | h'
      · rw [R.hom_tau P h', ← R.sum_idem]
        exact (show Commute _ _ from StendhalAlgebra.tau_mul_tau P Λ
          (by simp [R, Placement.right]; omega)).mul_right
          (Commute.sum_right _ _ _ fun z _ => htR c h z)
      · simp [StendhalAlgebra.tau_out P _ h']

/-- Juxtaposition, `T̃(ν) ⊗ T̃(ν') → T̃(ν + ν')`. -/
def juxtapose : StendhalAlgebra P (fun a => Λ (Fin.castAdd m a)) ν ⊗[k]
    StendhalAlgebra P (fun b => Λ (Fin.natAdd ℓ b)) ν' →ₙₐ[k] StendhalAlgebra P Λ (ν + ν') :=
  NonUnitalAlgHom.mulTensor ((Placement.left ν ν' Λ).hom P) ((Placement.right ν ν' Λ).hom P)
    (commute_left_right P Λ ν ν')

/-- A juxtaposition is the product of the two placed diagrams. -/
lemma juxtapose_tmul (a : StendhalAlgebra P (fun a => Λ (Fin.castAdd m a)) ν)
    (b : StendhalAlgebra P (fun b => Λ (Fin.natAdd ℓ b)) ν') :
    juxtapose P Λ ν ν' (a ⊗ₜ b) =
      (Placement.left ν ν' Λ).hom P a * (Placement.right ν ν' Λ).hom P b := rfl

/-- Idempotents of triples juxtapose to those of juxtaposed triples. -/
@[simp] lemma juxtapose_e (w : Triple ν ℓ) (z : Triple ν' m) :
    juxtapose P Λ ν ν' (e P _ w ⊗ₜ e P _ z) = e P Λ (w.append z) := by
  rw [juxtapose_tmul, Placement.hom_e, Placement.hom_e]
  exact (Placement.idem_left_mul_idem_right ν ν' Λ P w z).1

/-- Degrees add under juxtaposition. -/
lemma juxtapose_mem_degreePiece ⦃i j : ℤ⦄ ⦃a : StendhalAlgebra P (fun a => Λ (Fin.castAdd m a)) ν⦄
    ⦃b : StendhalAlgebra P (fun b => Λ (Fin.natAdd ℓ b)) ν'⦄
    (ha : a ∈ degreePiece P _ ν i) (hb : b ∈ degreePiece P _ ν' j) :
    juxtapose P Λ ν ν' (a ⊗ₜ b) ∈ degreePiece P Λ (ν + ν') (i + j) := by
  rw [juxtapose_tmul]
  exact SetLike.GradedMul.mul_mem ((Placement.left ν ν' Λ).hom_mem_degreePiece P ha)
    ((Placement.right ν ν' Λ).hom_mem_degreePiece P hb)

variable (lam : Fin 0 → I → ℕ) {ν}

/-- The values on generators of `StendhalAlgebra.ofKLR`. -/
def ofKLRGen : KLR.Gen ν → StendhalAlgebra P lam ν
  | .e s => e P lam (Triple.ofSeq s)
  | .x a => x P lam ν a
  | .tau a => tau P lam ν a

open scoped Classical in
/-- The images of the generators satisfy the KLR relations. -/
lemma ofKLRGen_rel {p q : FreeAlgebra k (KLR.Gen ν)} (h : KLR.Rel P ν p q) :
    FreeAlgebra.lift k (ofKLRGen P lam) p = FreeAlgebra.lift k (ofKLRGen P lam) q := by
  cases h with
  | e_mul_e s t =>
    simp only [ofKLRGen, map_mul, apply_ite, map_zero, FreeAlgebra.lift_ι_apply, e_mul_e,
      Triple.ofSeq_bijective.1.eq_iff]
    split_ifs <;> rfl
  | sum_e =>
    simp only [map_sum, map_one, FreeAlgebra.lift_ι_apply, ofKLRGen]
    rw [← sum_e P lam]
    exact Triple.ofSeq_bijective.sum_comp fun w => e P lam w
  | x_out a h => simpa [ofKLRGen] using x_out P lam (ν := ν) (a := a) (by simpa using h)
  | tau_out a h => simpa [ofKLRGen] using tau_out P lam (ν := ν) (a := a) (by simpa using h)
  | x_mul_e a s => simp [ofKLRGen, x_mul_e]
  | tau_mul_e a s =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply, ofKLRGen]
    rcases lt_or_ge (a + 1) (KLR.size ν) with h | h
    · rw [tau_mul_e, Triple.ofSeq_swap s h]
    · simp [tau_out P lam (ν := ν) (a := a) (by simpa using h)]
  | x_mul_x a b => simpa [ofKLRGen] using x_mul_x P lam (ν := ν) a b
  | tau_mul_tau a b h => simpa [ofKLRGen] using tau_mul_tau P lam (ν := ν) h
  | tau_mul_x a b h h' => simpa [ofKLRGen] using tau_mul_x P lam (ν := ν) h h'
  | tau_mul_x_left s l₁ l₂ i j hs =>
    simpa [ofKLRGen, apply_ite] using tau_mul_x_left P lam (w := Triple.ofSeq s)
      (l₁ := l₁.map some) (l₂ := l₂.map some) (p := some i) (q := some j) (by simp [hs])
      (List.length_map _).symm
  | x_mul_tau_left s l₁ l₂ i j hs =>
    simpa [ofKLRGen, apply_ite] using x_mul_tau_left P lam (w := Triple.ofSeq s)
      (l₁ := l₁.map some) (l₂ := l₂.map some) (p := some i) (q := some j) (by simp [hs])
      (List.length_map _).symm
  | tau_sq s l₁ l₂ i j hs =>
    simpa [ofKLRGen] using tau_sq_black P lam (w := Triple.ofSeq s) (l₁ := l₁.map some)
      (l₂ := l₂.map some) (i := i) (j := j) (by simp [hs]) (List.length_map _).symm
  | braid s l₁ l₂ i j l hs =>
    simpa [ofKLRGen, apply_ite] using braid_black P lam (w := Triple.ofSeq s) (l₁ := l₁.map some)
      (l₂ := l₂.map some) (i := i) (j := j) (l := l) (by simp [hs]) (List.length_map _).symm

variable (ν)

/-- KLR diagrams are Stendhal diagrams without red strands. -/
def ofKLR : KLRAlgebra P ν →ₐ[k] StendhalAlgebra P lam ν :=
  KLR.lift (ofKLRGen P lam) fun _ _ => ofKLRGen_rel P lam

variable {ν}

/-- Idempotents of colour sequences go to those of their triples. -/
@[simp] lemma ofKLR_e (s : KLR.Seq ν) :
    ofKLR P ν lam (KLR.e P s) = e P lam (Triple.ofSeq s) := KLR.lift_mk _ _ _

/-- Dots go to dots. -/
lemma ofKLR_x (a : ℕ) : ofKLR P ν lam (KLR.x P ν a) = x P lam ν a := KLR.lift_mk _ _ _

/-- Crossings go to crossings. -/
lemma ofKLR_tau (a : ℕ) : ofKLR P ν lam (KLR.tau P ν a) = tau P lam ν a := KLR.lift_mk _ _ _

/-- The map keeps degrees. -/
lemma ofKLR_mem_degreePiece {n : ℤ} {b : KLRAlgebra P ν} (hb : b ∈ KLR.degreePiece P ν n) :
    ofKLR P ν lam b ∈ degreePiece P lam ν n := by
  refine KLR.map_mem_of_generators P (degreePiece P lam ν)
    (fun _ _ _ _ hy hz => SetLike.GradedMul.mul_mem hy hz) (ofKLR P ν lam).toNonUnitalAlgHom
    ?_ (fun s => ?_) (fun a s => ?_) (fun a s => ?_) hb
  · show ofKLR P ν lam 1 ∈ _
    rw [map_one]
    exact SetLike.GradedOne.one_mem
  · show ofKLR P ν lam _ ∈ _
    rw [ofKLR_e]
    exact Submodule.subset_span (Stendhal.HasDegree.e _)
  · show ofKLR P ν lam _ ∈ _
    rw [map_mul, ofKLR_x, ofKLR_e]
    have hd : Stendhal.dotDegree D (Triple.ofSeq s).1 a = KLR.dotDegree D s.1 a := by
      rcases h : s.1[a]? with _ | i <;> simp [Stendhal.dotDegree, KLR.dotDegree, h]
    exact hd ▸ Submodule.subset_span (Stendhal.HasDegree.x a _)
  · show ofKLR P ν lam _ ∈ _
    rw [map_mul, ofKLR_tau, ofKLR_e]
    have hd : Stendhal.crossingDegree D lam (Triple.ofSeq s).1 a =
        KLR.crossingDegree D s.1 a := by
      rcases h : s.1[a]? with _ | i <;> rcases h' : s.1[a + 1]? with _ | j <;>
        simp [Stendhal.crossingDegree, KLR.crossingDegree, h, h']
    exact hd ▸ Submodule.subset_span (Stendhal.HasDegree.tau a _)

end StendhalAlgebra

namespace Stendhal.Placement

variable {k : Type v} [CommRing k] {D : CartanDatum I} (P : KLRParameters D k) {m L : ℕ}
  {lam : Fin m → I → ℕ} {Λ : Fin L → I → ℕ} {ν N : I →₀ ℕ} (π : Placement lam Λ ν N)

/-- A placement that keeps violated triples violated descends to the quotients. -/
def quotientHom (hπ : ∀ c w, w.IsViolated → (π.place c w).IsViolated) :
    TensorProductAlgebra P lam ν →ₙₐ[k] TensorProductAlgebra P Λ N :=
  RingQuot.liftNonUnital
    ((TensorProductAlgebra.ofStendhal P Λ N).toNonUnitalAlgHom.comp (π.hom P))
    (fun _ _ ⟨w, hw, ha, hb⟩ => by
      subst ha hb
      rw [map_zero]
      show TensorProductAlgebra.ofStendhal P Λ N (π.hom P _) = 0
      rw [hom_e, idem, map_sum]
      exact Finset.sum_eq_zero fun c _ =>
        TensorProductAlgebra.e_eq_zero_of_isViolated P Λ (hπ c w hw))

variable {hπ : ∀ c w, w.IsViolated → (π.place c w).IsViolated}

/-- The descended map is the placed diagram on representatives. -/
@[simp] lemma quotientHom_ofStendhal (r : StendhalAlgebra P lam ν) :
    π.quotientHom P hπ (TensorProductAlgebra.ofStendhal P lam ν r) =
      TensorProductAlgebra.ofStendhal P Λ N (π.hom P r) :=
  RingQuot.liftNonUnital_mkAlgHom _ _ r

/-- The descended map keeps degrees. -/
lemma quotientHom_mem_degreePiece {n : ℤ} {r : TensorProductAlgebra P lam ν}
    (hr : r ∈ TensorProductAlgebra.degreePiece P lam ν n) :
    π.quotientHom P hπ r ∈ TensorProductAlgebra.degreePiece P Λ N n := by
  obtain ⟨r, hr, rfl⟩ := hr
  exact ⟨π.hom P r, π.hom_mem_degreePiece P hr, (π.quotientHom_ofStendhal P r).symm⟩

end Stendhal.Placement

namespace TensorProductAlgebra

open Stendhal

variable {k : Type v} [CommRing k] {D : CartanDatum I} (P : KLRParameters D k) {ℓ m : ℕ}

section general

variable (Λ : Fin (ℓ + m) → I → ℕ) (ν ν' : I →₀ ℕ)

/-- The left factor, as diagrams of the quotient. -/
def leftHom : TensorProductAlgebra P (fun a => Λ (Fin.castAdd m a)) ν →ₙₐ[k]
    TensorProductAlgebra P Λ (ν + ν') :=
  (Placement.left ν ν' Λ).quotientHom P (Placement.left_isViolated ν ν' Λ)

/-- Its value on a representative. -/
lemma leftHom_ofStendhal (a : StendhalAlgebra P (fun a => Λ (Fin.castAdd m a)) ν) :
    leftHom P Λ ν ν' (ofStendhal P _ ν a) =
      ofStendhal P Λ (ν + ν') ((Placement.left ν ν' Λ).hom P a) :=
  Placement.quotientHom_ofStendhal P (Placement.left ν ν' Λ) a

/-- Juxtaposition, `T(ν) ⊗ T̃(ν') → T(ν + ν')`. -/
def juxtapose : TensorProductAlgebra P (fun a => Λ (Fin.castAdd m a)) ν ⊗[k]
    StendhalAlgebra P (fun b => Λ (Fin.natAdd ℓ b)) ν' →ₙₐ[k]
      TensorProductAlgebra P Λ (ν + ν') :=
  NonUnitalAlgHom.mulTensor (leftHom P Λ ν ν')
    ((ofStendhal P Λ (ν + ν')).toNonUnitalAlgHom.comp ((Placement.right ν ν' Λ).hom P))
    fun a b => by
      obtain ⟨a, rfl⟩ := ofStendhal_surjective P _ a
      rw [leftHom_ofStendhal]
      exact (StendhalAlgebra.commute_left_right P Λ ν ν' a b).map (ofStendhal P Λ (ν + ν'))

/-- Juxtaposition descends from that of Stendhal diagrams. -/
@[simp] lemma juxtapose_ofStendhal (a : StendhalAlgebra P (fun a => Λ (Fin.castAdd m a)) ν)
    (b : StendhalAlgebra P (fun b => Λ (Fin.natAdd ℓ b)) ν') :
    juxtapose P Λ ν ν' (ofStendhal P _ ν a ⊗ₜ b) =
      ofStendhal P Λ (ν + ν') (StendhalAlgebra.juxtapose P Λ ν ν' (a ⊗ₜ b)) := by
  rw [StendhalAlgebra.juxtapose_tmul, map_mul, juxtapose, NonUnitalAlgHom.mulTensor_tmul,
    leftHom_ofStendhal]
  rfl

/-- Degrees add under juxtaposition. -/
lemma juxtapose_mem_degreePiece ⦃i j : ℤ⦄
    ⦃a : TensorProductAlgebra P (fun a => Λ (Fin.castAdd m a)) ν⦄
    ⦃b : StendhalAlgebra P (fun b => Λ (Fin.natAdd ℓ b)) ν'⦄
    (ha : a ∈ degreePiece P _ ν i) (hb : b ∈ StendhalAlgebra.degreePiece P _ ν' j) :
    juxtapose P Λ ν ν' (a ⊗ₜ b) ∈ degreePiece P Λ (ν + ν') (i + j) := by
  obtain ⟨a, ha, rfl⟩ := ha
  exact ⟨_, StendhalAlgebra.juxtapose_mem_degreePiece P Λ ν ν' ha hb,
    (juxtapose_ofStendhal P Λ ν ν' a b).symm⟩

end general

variable (lam : Fin ℓ → I → ℕ) (ν μ : I →₀ ℕ)

/-- KLR diagrams to the right, `T(ν) ⊗ R(μ) → T(ν + μ)`. -/
def appendBlack : TensorProductAlgebra P lam ν ⊗[k] KLRAlgebra P μ →ₙₐ[k]
    TensorProductAlgebra P lam (ν + μ) :=
  (juxtapose P (ℓ := ℓ) (m := 0) lam ν μ).comp
    (Algebra.TensorProduct.map (AlgHom.id k _)
      (StendhalAlgebra.ofKLR P μ fun b => lam (Fin.natAdd ℓ b))).toNonUnitalAlgHom

/-- Idempotents go to those of the appended triples. -/
@[simp] lemma appendBlack_e (w : Triple ν ℓ) (s : KLR.Seq μ) :
    appendBlack P lam ν μ (e P lam w ⊗ₜ KLR.e P s) =
      e P lam (w.append (Triple.ofSeq s) : Triple (ν + μ) ℓ) := by
  show juxtapose P (ℓ := ℓ) (m := 0) lam ν μ (_ ⊗ₜ StendhalAlgebra.ofKLR P μ _ _) = _
  rw [StendhalAlgebra.ofKLR_e]
  exact (juxtapose_ofStendhal P (ℓ := ℓ) (m := 0) lam ν μ _ _).trans
    (congrArg _ (StendhalAlgebra.juxtapose_e P (ℓ := ℓ) (m := 0) lam ν μ w _))

/-- Degrees add under appending. -/
lemma appendBlack_mem_degreePiece ⦃i j : ℤ⦄ ⦃a : TensorProductAlgebra P lam ν⦄
    ⦃b : KLRAlgebra P μ⦄ (ha : a ∈ degreePiece P lam ν i) (hb : b ∈ KLR.degreePiece P μ j) :
    appendBlack P lam ν μ (a ⊗ₜ b) ∈ degreePiece P lam (ν + μ) (i + j) :=
  juxtapose_mem_degreePiece P (ℓ := ℓ) (m := 0) lam ν μ ha
    (StendhalAlgebra.ofKLR_mem_degreePiece P _ hb)

variable (lam : Fin (ℓ + 1) → I → ℕ)

/-- A red strand to the right, `T^{init lam}(ν) → T^lam(ν)`. -/
def appendRed : TensorProductAlgebra P (Fin.init lam) ν →ₙₐ[k] TensorProductAlgebra P lam ν :=
  (Placement.lastRed ν lam).quotientHom P fun _ _ ⟨i, l, hl⟩ =>
    ⟨i, l ++ [none], by simp [Placement.lastRed, hl]⟩

/-- Idempotents go to those of the triples with a red strand appended. -/
@[simp] lemma appendRed_e (w : Triple ν ℓ) :
    appendRed P ν lam (e P (Fin.init lam) w) =
      e P lam ((Placement.lastRed ν lam).place ⟨⟩ w) := by
  refine (Placement.quotientHom_ofStendhal P (Placement.lastRed ν lam) _).trans ?_
  rw [Placement.hom_e, Placement.idem]
  refine congrArg _ (Finset.sum_eq_single_of_mem (PUnit.unit :
    (Placement.lastRed ν lam).Context) (Finset.mem_univ _) ?_)
  exact fun _ _ h => absurd rfl h

/-- Appending a red strand keeps degrees. -/
lemma appendRed_mem_degreePiece {n : ℤ} {a : TensorProductAlgebra P (Fin.init lam) ν}
    (ha : a ∈ degreePiece P (Fin.init lam) ν n) :
    appendRed P ν lam a ∈ degreePiece P lam ν n :=
  (Placement.lastRed ν lam).quotientHom_mem_degreePiece P ha

end TensorProductAlgebra

end Canon

end
