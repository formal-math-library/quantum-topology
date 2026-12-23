import Canon.Other.Proofs.Lemmas.FiniteType.Associator.InverseHexagon
import Canon.Other.Proofs.Lemmas.FiniteType.Associator.StrandSystem
import Canon.Other.Proofs.Lemmas.FiniteType.StrandSystem.Cocycle

/-!
# Associators up to twisting

If two associators agree below degree `n`, twisting one of them by `1 + f` for a suitable `f` of
degree `n` makes them agree in degree `n` too; the product of these twists converges.
-/

noncomputable section

namespace Canon.FiniteType.ChordSeries

open GradedCompletion

variable {R : Type*} [CommRing R] {n : ℕ}

theorem twist_sub_twist_mem_degreeGE {F G : (ChordSeries R 2)ˣ}
    (h : (F : ChordSeries R 2) - G ∈ degreeGE n) (Φ : ChordSeries R 3) :
    twist F Φ - twist G Φ ∈ degreeGE n := by
  have h' := units_inv_sub_inv_mem_degreeGE h
  refine mul_sub_mul_mem_degreeGE (mul_sub_mul_mem_degreeGE (mul_sub_mul_mem_degreeGE
    (mul_sub_mul_mem_degreeGE ?_ ?_) (by rw [sub_self]; exact zero_mem _)) ?_) ?_
  · rw [← map_sub]; exact extendStrands_mem_degreeGE _ h'
  · rw [← map_sub]; exact pullStrands_mem_degreeGE _ h'
  · rw [← map_sub]; exact pullStrands_mem_degreeGE _ h
  · rw [← map_sub]; exact extendStrands_mem_degreeGE _ h

@[simp]
theorem twist_one (Φ : ChordSeries R 3) : twist 1 Φ = Φ := by
  simp [twist]

theorem component_twist_sub {F : (ChordSeries R 2)ˣ} {Φ : ChordSeries R 3}
    (hF : GradedCompletion.component 0 (F : ChordSeries R 2) = 1)
    (hΦ : GradedCompletion.component 0 Φ = 1)
    (h : (F : ChordSeries R 2) - 1 ∈ degreeGE n) :
    component R 3 n (twist F Φ - Φ) =
      FramedChordSpace.doubleStrand 0 (component R 2 n ((F : ChordSeries R 2) - 1)) +
        FramedChordSpace.extendStrands Fin.castSuccEmb
          (component R 2 n ((F : ChordSeries R 2) - 1)) -
        FramedChordSpace.extendStrands (Fin.succEmb 2)
          (component R 2 n ((F : ChordSeries R 2) - 1)) -
        FramedChordSpace.doubleStrand 1 (component R 2 n ((F : ChordSeries R 2) - 1)) := by
  have hG := component_zero_units_inv F hF
  have h' : (((F⁻¹ : (ChordSeries R 2)ˣ) : ChordSeries R 2)) - 1 ∈ degreeGE n := by
    simpa using units_inv_sub_inv_mem_degreeGE (v := 1) h
  have hneg : component R 2 n (((F⁻¹ : (ChordSeries R 2)ˣ) : ChordSeries R 2) - 1) =
      -component R 2 n ((F : ChordSeries R 2) - 1) := by
    have key := component_mul_sub_mul (x := (1 : ChordSeries R 2)) (y := 1) h h'
      (by rw [GradedCompletion.component_one, if_pos rfl]) hG
    rw [Units.mul_inv, one_mul, sub_self, map_zero] at key
    exact eq_neg_of_add_eq_zero_right key.symm
  have si := (map_sub idTensor ((F⁻¹ : (ChordSeries R 2)ˣ) : ChordSeries R 2) 1).trans
    (congrArg _ (map_one idTensor))
  have sd := (map_sub (doubleStrand (R := R) (1 : Fin 2))
    ((F⁻¹ : (ChordSeries R 2)ˣ) : ChordSeries R 2) 1).trans (congrArg _ (map_one (doubleStrand 1)))
  have sd' := (map_sub (doubleStrand (R := R) (0 : Fin 2)) (F : ChordSeries R 2) 1).trans
    (congrArg _ (map_one (doubleStrand 0)))
  have st := (map_sub tensorId (F : ChordSeries R 2) 1).trans (congrArg _ (map_one tensorId))
  have hi := si ▸ extendStrands_mem_degreeGE (Fin.succEmb 2) h'
  have hd := sd ▸ pullStrands_mem_degreeGE (Fin.predAbove (1 : Fin 2)) h'
  have hd' := sd' ▸ pullStrands_mem_degreeGE (Fin.predAbove (0 : Fin 2)) h
  have ht := st ▸ extendStrands_mem_degreeGE Fin.castSuccEmb h
  have hz : Φ - Φ ∈ degreeGE n := by rw [sub_self]; exact zero_mem _
  have c₁ : GradedCompletion.component 0 (1 : ChordSeries R 3) = 1 := by
    rw [GradedCompletion.component_one, if_pos rfl]
  have hd₀ : GradedCompletion.component 0 (doubleStrand 0 (F : ChordSeries R 2)) = 1 :=
    component_zero_pullStrands _ hF
  have c₂ : GradedCompletion.component 0 ((1 : ChordSeries R 3) * 1) = 1 := by
    rw [one_mul, c₁]
  have c₃ : GradedCompletion.component 0 ((1 : ChordSeries R 3) * 1 * Φ) = 1 :=
    component_zero_mul_eq_one c₂ hΦ
  have c₄ : GradedCompletion.component 0 ((1 : ChordSeries R 3) * 1 * Φ * 1) = 1 :=
    component_zero_mul_eq_one c₃ c₁
  have e₁ := component_mul_sub_mul hi hd c₁ (component_zero_pullStrands _ hG)
  have e₂ := component_mul_sub_mul (mul_sub_mul_mem_degreeGE hi hd) hz c₂ hΦ
  have e₃ := component_mul_sub_mul
    (mul_sub_mul_mem_degreeGE (mul_sub_mul_mem_degreeGE hi hd) hz) hd' c₃ hd₀
  have e₄ := component_mul_sub_mul
    (mul_sub_mul_mem_degreeGE (mul_sub_mul_mem_degreeGE (mul_sub_mul_mem_degreeGE hi hd) hz) hd')
    ht c₄ (component_zero_extendStrands _ hF)
  rw [e₃, e₂, e₁] at e₄
  simp only [one_mul, mul_one, sub_self, map_zero, add_zero] at e₄
  rw [show twist F Φ = idTensor ↑F⁻¹ * doubleStrand 1 ↑F⁻¹ * Φ * doubleStrand 0 ↑F * tensorId ↑F
    from rfl, e₄]
  rw [← si, ← sd, ← sd', ← st]
  simp only [idTensor, tensorId, doubleStrand, FramedChordSpace.doubleStrand,
    component_extendStrands, component_pullStrands, hneg, map_neg]
  abel

end Canon.FiniteType.ChordSeries

namespace Canon.FiniteType

open GradedCompletion ChordSeries

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- A class of degree `n + 1` that satisfies the linearised equations of an associator is the
change of an associator in that degree under a symmetric twist by `1 + f`, with `f` of degree
`n + 1`. -/
theorem IsAssociator.exists_twist_component_eq {Φ : ChordSeries K 3} (hΦ : IsAssociator Φ)
    {φ : FramedChordSpace K (Skeleton.strands 3) (n + 1)}
    (hε : ∀ i : Fin 3, FramedChordSpace.deleteStrand i φ = 0)
    (hskew : FramedChordSpace.permuteStrands (Equiv.swap 0 2) φ = -φ)
    (hd : FramedChordSpace.extendStrands (Fin.succEmb 3) φ + FramedChordSpace.doubleStrand 1 φ +
        FramedChordSpace.extendStrands Fin.castSuccEmb φ =
      FramedChordSpace.doubleStrand 2 φ + FramedChordSpace.doubleStrand 0 φ)
    (hc : φ + FramedChordSpace.permuteStrands (finRotate 3) φ +
      FramedChordSpace.permuteStrands (finRotate 3)
        (FramedChordSpace.permuteStrands (finRotate 3) φ) = 0) :
    ∃ F : (ChordSeries K 2)ˣ, IsSymmetric (F : ChordSeries K 2) ∧
      (∀ i : Fin 2, deleteStrand i (F : ChordSeries K 2) = 1) ∧
      (F : ChordSeries K 2) - 1 ∈ degreeGE (n + 1) ∧
      component K 3 (n + 1) (ChordSeries.twist F Φ - Φ) = φ := by
  have hΦ₀ := component_zero_of_isStronglyInvertible hΦ.1
  obtain ⟨ψ, hsymm, hdel, hψ⟩ := (FramedChordSpace.strandSystem K (n + 1)).exists_coboundary φ
    (by simpa [StrandSystem.delete, FramedChordSpace.strandSystem_pull,
      FramedChordSpace.deleteStrand] using hε)
    (by simpa [FramedChordSpace.strandSystem_permute] using hskew)
    (by simpa [StrandSystem.double, FramedChordSpace.strandSystem_pull,
      FramedChordSpace.strandSystem_extend, FramedChordSpace.doubleStrand] using hd)
    (by simpa [FramedChordSpace.strandSystem_permute] using hc)
  simp only [StrandSystem.delete, StrandSystem.coboundary_apply, StrandSystem.double,
    FramedChordSpace.strandSystem_pull, FramedChordSpace.strandSystem_permute,
    FramedChordSpace.strandSystem_extend] at hsymm hdel hψ
  set g : ChordSeries K 2 := ChordSeries.mk (Pi.single (n + 1) (-ψ)) with hg
  have hg' : g ∈ degreeGE (n + 1) :=
    mem_degreeGE_iff.2 fun k hk => by rw [hg, ChordSeries.component_mk, Pi.single_eq_of_ne hk.ne]
  have h₀ : GradedCompletion.component 0 (1 + g) = 1 := by
    rw [map_add, GradedCompletion.component_one, if_pos rfl, hg' 0 n.succ_pos, add_zero]
  have hF : ((isUnit_of_component_zero_eq_one h₀).unit : ChordSeries K 2) - 1 = g := by simp
  have hmap : ∀ {m : ℕ} (φ : ChordSeries K 2 →ₐ[K] ChordSeries K m)
      (φ' : ∀ k, FramedChordSpace K (Skeleton.strands 2) k →ₗ[K]
        FramedChordSpace K (Skeleton.strands m) k),
      (∀ x k, component K m k (φ x) = φ' k (component K 2 k x)) →
        φ' (n + 1) ψ = 0 → φ g = 0 := fun φ φ' hφ h0 => ChordSeries.ext fun k => by
    rw [hφ, map_zero, hg, ChordSeries.component_mk]
    rcases eq_or_ne k (n + 1) with rfl | hk
    · rw [Pi.single_eq_same, map_neg, h0, neg_zero]
    · rw [Pi.single_eq_of_ne hk, map_zero]
  refine ⟨(isUnit_of_component_zero_eq_one h₀).unit, ?_, fun i => ?_, hF.symm ▸ hg', ?_⟩
  · rw [IsUnit.unit_spec, IsSymmetric, map_add, map_one]
    refine congrArg (1 + ·) (ChordSeries.ext fun k => ?_)
    rw [ChordSeries.permuteStrands, component_extendStrands, hg, ChordSeries.component_mk]
    rcases eq_or_ne k (n + 1) with rfl | hk
    · rw [Pi.single_eq_same, map_neg]
      exact congrArg Neg.neg hsymm
    · rw [Pi.single_eq_of_ne hk, map_zero]
  · rw [IsUnit.unit_spec, map_add, map_one, hmap (deleteStrand i)
      (fun _ => FramedChordSpace.deleteStrand i) (fun x k => component_pullStrands _ x k) (hdel i),
      add_zero]
  · rw [component_twist_sub (by rw [IsUnit.unit_spec, h₀]) hΦ₀ (hF.symm ▸ hg'), hF, hg,
      ChordSeries.component_mk, Pi.single_eq_same, hψ]
    simp only [map_neg, FramedChordSpace.doubleStrand]
    abel

/-- If two associators agree below degree `n + 1`, a symmetric twist by `1 + f`, with `f` of
degree `n + 1`, makes them agree in degree `n + 1` as well. -/
theorem IsAssociator.exists_twist_succ {Φ Ψ : ChordSeries K 3} (hΦ : IsAssociator Φ)
    (hΨ : IsAssociator Ψ) (h : Ψ - Φ ∈ degreeGE (n + 1)) :
    ∃ F : (ChordSeries K 2)ˣ, IsSymmetric (F : ChordSeries K 2) ∧
      (∀ i : Fin 2, deleteStrand i (F : ChordSeries K 2) = 1) ∧
      (F : ChordSeries K 2) - 1 ∈ degreeGE (n + 1) ∧
      Ψ - ChordSeries.twist F Φ ∈ degreeGE (n + 2) := by
  have hΦ₀ := component_zero_of_isStronglyInvertible hΦ.1
  have hΨ₀ := component_zero_of_isStronglyInvertible hΨ.1
  obtain ⟨F, hs, hdel, hF, hcomp⟩ := hΦ.exists_twist_component_eq
    (deleteStrand_component_sub hΦ.1 hΨ.1)
    (skew_component_sub hΦ.2.1 hΨ.2.1 hΦ₀ hΨ₀ h)
    (coboundary_component_sub hΦ.2.2.1 hΨ.2.2.1 hΦ₀ hΨ₀ h)
    (cyclic_component_sub hΦ hΨ h)
  have hlow : ChordSeries.twist F Φ - Φ ∈ degreeGE (n + 1) := by
    simpa using twist_sub_twist_mem_degreeGE (G := 1) (by rwa [Units.val_one]) Φ
  refine ⟨F, hs, hdel, hF, ?_⟩
  rw [show Ψ - ChordSeries.twist F Φ = (Ψ - Φ) - (ChordSeries.twist F Φ - Φ) from
    (sub_sub_sub_cancel_right _ _ _).symm]
  refine mem_degreeGE_iff.2 fun k hk => ?_
  rcases eq_or_ne k (n + 1) with rfl | hne
  · rw [map_sub (component K 3 (n + 1)) (Ψ - Φ), hcomp, sub_self]
  · rw [map_sub (component K 3 k) (Ψ - Φ), mem_degreeGE_iff.1 h k (by omega),
      mem_degreeGE_iff.1 hlow k (by omega), sub_zero]

/-- Two associators differ by the twist by a symmetric element which both deletions send to `1`. -/
theorem IsAssociator.exists_twist_eq {Φ Ψ : ChordSeries K 3} (hΦ : IsAssociator Φ)
    (hΨ : IsAssociator Ψ) :
    ∃ F : (ChordSeries K 2)ˣ, IsSymmetric (F : ChordSeries K 2) ∧
      (∀ i : Fin 2, deleteStrand i (F : ChordSeries K 2) = 1) ∧ Ψ = ChordSeries.twist F Φ := by
  let Good (n : ℕ) := {F : (ChordSeries K 2)ˣ // IsSymmetric (F : ChordSeries K 2) ∧
    (∀ i : Fin 2, deleteStrand i (F : ChordSeries K 2) = 1) ∧
      Ψ - ChordSeries.twist F Φ ∈ degreeGE (n + 1)}
  let start : Good 0 := ⟨1, map_one _, fun i => map_one _, fun k hk => by
    obtain rfl : k = 0 := by omega
    rw [twist_one, map_sub, component_zero_of_isStronglyInvertible hΦ.1,
      component_zero_of_isStronglyInvertible hΨ.1, sub_self]⟩
  have next : ∀ n (F : Good n), ∃ G : Good (n + 1),
      (G.1 : ChordSeries K 2) - F.1 ∈ degreeGE (n + 1) := fun n ⟨F, hs, hd, hF⟩ => by
    obtain ⟨G, gs, gd, g1, hG⟩ :=
      (hΦ.twist hs fun i => ⟨1, by rw [hd i, map_one]⟩).exists_twist_succ hΨ hF
    refine ⟨⟨F * G, ?_, fun i => ?_, by rwa [twist_mul]⟩, ?_⟩
    · rw [IsSymmetric, Units.val_mul, map_mul, hs, gs]
    · rw [Units.val_mul, map_mul, hd i, gd i, one_mul]
    · rw [Units.val_mul, ← mul_sub_one]
      exact mul_mem_degreeGE_left g1
  choose G hG using next
  let F : ∀ n, Good n := fun n => Nat.rec start (fun k Fk => G k Fk) n
  have stable : ∀ n k, k ≤ n →
      component K 2 k (F n).1 = component K 2 k ((F k).1 : ChordSeries K 2) := by
    intro n
    induction n with
    | zero => intro k hk; obtain rfl := Nat.le_zero.1 hk; rfl
    | succ n ih =>
      intro k hk
      rcases hk.lt_or_eq with hk | rfl
      · rw [← ih k (by omega), ← sub_eq_zero, ← map_sub]
        exact mem_degreeGE_iff.1 (hG n (F n)) k hk
      · rfl
  set x : ChordSeries K 2 := ChordSeries.mk fun k => component K 2 k (F k).1 with hx
  have hxF : ∀ n, x - (F n).1 ∈ degreeGE (n + 1) := fun n => mem_degreeGE_iff.2 fun k hk => by
    rw [map_sub, hx, ChordSeries.component_mk, stable n k (by omega), sub_self]
  have hx₀ : GradedCompletion.component 0 x = 1 :=
    component_zero_eq_one_iff.2 (by
      rw [hx, ChordSeries.component_mk]
      exact component_zero_one (R := K) (m := 2))
  refine ⟨(isUnit_of_component_zero_eq_one hx₀).unit, ?_, fun i => ?_, ?_⟩
  · rw [IsUnit.unit_spec, IsSymmetric]
    refine ChordSeries.ext fun k => ?_
    rw [hx, ChordSeries.permuteStrands, component_extendStrands, ChordSeries.component_mk,
      ← component_extendStrands]
    exact congrArg (component K 2 k) (F k).2.1
  · rw [IsUnit.unit_spec]
    refine ChordSeries.ext fun k => ?_
    rw [hx, deleteStrand, component_pullStrands, ChordSeries.component_mk, ← component_pullStrands]
    exact congrArg (component K 1 k) ((F k).2.2.1 i)
  · refine sub_eq_zero.1 (ChordSeries.ext fun k => ?_)
    have hk := twist_sub_twist_mem_degreeGE (F := (isUnit_of_component_zero_eq_one hx₀).unit)
      (G := (F k).1) (by rw [IsUnit.unit_spec]; exact hxF k) Φ
    rw [map_zero, ← sub_sub_sub_cancel_right Ψ _ (ChordSeries.twist (F k).1 Φ), map_sub,
      mem_degreeGE_iff.1 (F k).2.2.2 k k.lt_succ_self, mem_degreeGE_iff.1 hk k k.lt_succ_self,
      sub_zero]

end Canon.FiniteType
