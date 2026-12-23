import Canon.Other.Proofs.Lemmas.QuantumGroup.BeadLegs.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Finsupp.Basic

/-!
# Merging legs of products of beads

When two legs are merged the signed numbers of beads are pushed forward: beads between the two
legs become inverse ribbon elements of the merged leg. Two spare legs are used to take a product of
several such beads apart.

## Main statements

* `Canon.BeadLegs.InClass.merge`: merging pushes the signed numbers forward.
-/

noncomputable section

namespace Canon.BeadLegs

variable {ι A : Type*} [DecidableEq ι] [Ring A] {B : BeadLegs ι A}

/-- The leg `b` renamed `a`. -/
def renameLeg (a b : ι) (x : ι) : ι :=
  if x = b then a else x

/-- A signed bead with its legs renamed. -/
def mapBead (φ : ι → ι) (f : (ι × ι) × Bool) : (ι × ι) × Bool := (Prod.map φ φ f.1, f.2)

omit [DecidableEq ι] in
theorem numBeads_map (φ : ι → ι) (L : List ((ι × ι) × Bool)) :
    numBeads (L.map (mapBead φ)) = (numBeads L).mapDomain (Prod.map φ φ) := by
  induction L with
  | nil => simp [numBeads, Finsupp.mapDomain_zero]
  | cons f L ih =>
    rw [List.map_cons, numBeads_cons, numBeads_cons, ih, Finsupp.mapDomain_add,
      Finsupp.mapDomain_single]
    rfl

/-- Merging takes a bead that misses the leg in front to the bead with its legs renamed. -/
theorem merge_signedBead {a b : ι} (hab : a ≠ b) (f : (ι × ι) × Bool) (h₁ : f.1.1 ≠ a)
    (h₂ : f.1.2 ≠ a) :
    B.merge a b (B.signedBead f) = B.signedBead (mapBead (renameLeg a b) f) := by
  obtain ⟨⟨p, q⟩, e⟩ := f
  simp only at h₁ h₂
  have hmem : ∀ x : A, x ∈ B.supp {p, q} → ∀ z,
      B.merge a b (z * x) = B.merge a b z * B.merge a b x := fun x hx z ↦
    B.merge_mul_right z hab hx (by simp [Ne.symm h₁, Ne.symm h₂])
  have key : B.merge a b (B.bead p q : A) = B.bead (renameLeg a b p) (renameLeg a b q) := by
    by_cases hp : p = b <;> by_cases hq : q = b <;> simp only [renameLeg, hp, hq, if_true, if_false]
    · exact B.merge_bead_self hab
    · exact B.merge_bead_fst hab h₂ hq
    · exact B.merge_bead_snd hab h₁ hp
    · simpa [B.merge_one] using B.merge_mul_left (S := {p, q}) 1 hab (B.bead_mem p q)
        (by simp [Ne.symm hp, Ne.symm hq])
  cases e
  · have h := hmem _ (B.bead_inv_mem p q) (B.bead p q)
    rw [Units.mul_inv, B.merge_one, key] at h
    simp only [signedBead, mapBead, Prod.map_apply, Bool.false_eq_true, if_false]
    exact ((Units.eq_inv_mul_iff_mul_eq _).2 h.symm).trans (mul_one _)
  · simpa [signedBead, mapBead] using key

/-- Merging takes a product of beads that miss the leg in front to the renamed product. -/
theorem merge_beadProd {a b : ι} (hab : a ≠ b) {L : List ((ι × ι) × Bool)}
    (hL : ∀ f ∈ L, f.1.1 ≠ a ∧ f.1.2 ≠ a) :
    B.merge a b (B.beadProd L) = B.beadProd (L.map (mapBead (renameLeg a b))) := by
  classical
  induction L with
  | nil => simp [beadProd, B.merge_one]
  | cons f L ih =>
    have hL' : ∀ g ∈ L, g.1.1 ≠ a ∧ g.1.2 ≠ a := fun g hg ↦ hL g (List.mem_cons_of_mem _ hg)
    set S := (L.map fun g ↦ g.1.1).toFinset ∪ (L.map fun g ↦ g.1.2).toFinset
    have hS : LiesIn S L := fun g hg ↦ by
      refine ⟨?_, ?_⟩ <;> simp only [S, Finset.mem_union, List.mem_toFinset, List.mem_map]
      · exact Or.inl ⟨g, hg, rfl⟩
      · exact Or.inr ⟨g, hg, rfl⟩
    have ha : a ∉ S := by
      simp only [S, Finset.mem_union, List.mem_toFinset, List.mem_map]
      rintro (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩)
      · exact (hL' g hg).1 rfl
      · exact (hL' g hg).2 rfl
    rw [beadProd_cons, Units.val_mul, B.merge_mul_right _ hab (B.beadProd_mem hS).1 ha,
      merge_signedBead hab f (hL f List.mem_cons_self).1 (hL f List.mem_cons_self).2, ih hL',
      List.map_cons, beadProd_cons, Units.val_mul]

variable {S : Finset ι} {a b c : ι} {x : A}

/-- A factor that misses the leg behind splits through a spare leg. -/
theorem merge_mul_eq_split {u : A} {T : Finset ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hu : u ∈ B.supp T) (hcT : c ∉ T) {z : A} {U : Finset ι} (hz : z ∈ B.supp U) (hcU : c ∉ U) :
    B.merge a b (u * z) = B.merge a c (B.merge a b (u * B.merge c b z)) := by
  rw [B.merge_assoc _ hab hac hbc, B.merge_mul_left _ hbc hu hcT, B.merge_merge hbc hz hcU]

/-- One bead between the merged legs becomes an inverse ribbon element, modulo the core. -/
theorem exists_merge_crossing (f : (ι × ι) × Bool) (hab : a ≠ b) (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∉ S) (hf : f.1 = (a, b) ∨ f.1 = (b, a)) (hx : x ∈ B.core) (hxS : x ∈ B.supp S) :
    ∃ y ∈ B.core, y ∈ B.supp (S.erase b) ∧
      B.merge a b (B.signedBead f * x) = B.signedBead ((a, a), f.2) * y := by
  have hac : a ≠ c := fun h ↦ hc (h ▸ ha)
  have hbc : b ≠ c := fun h ↦ hc (h ▸ hb)
  have hfT : f.1.1 ∈ ({a, b} : Finset ι) ∧ f.1.2 ∈ ({a, b} : Finset ι) := by
    rcases hf with h | h <;> simp [h]
  set T := insert c (S.erase b)
  have hbT : b ∉ T := by simp [T, hbc]
  obtain ⟨y, hy, e⟩ := B.merge_crossing (x := B.merge c b x) (S := T) f.1 f.2 hab hf
    (B.merge_mem_core hbc.symm hx) (B.merge_mem_supp hbc.symm hxS) hbT
  have hu : (B.signedBead ((a, a), f.2) : A) ∈ B.supp (S.erase b) :=
    signedBead_mem _ (Finset.mem_erase.2 ⟨hab, ha⟩) (Finset.mem_erase.2 ⟨hab, ha⟩)
  have heq : B.merge a b (B.signedBead f * x) =
      B.signedBead ((a, a), f.2) * B.merge a c y := by
    rw [merge_mul_eq_split hab hac hbc (signedBead_mem f hfT.1 hfT.2)
      (by simp [hac.symm, hbc.symm]) hxS hc]
    change B.merge a c (B.merge a b ((if f.2 then B.bead f.1.1 f.1.2
      else (B.bead f.1.1 f.1.2)⁻¹ : Aˣ) * B.merge c b x)) = _
    rw [e]
    exact B.merge_mul_left _ hac hu fun h ↦ hc (Finset.mem_of_mem_erase h)
  refine ⟨_, B.merge_mem_core hac hy, ?_, heq⟩
  have : B.merge a c y =
      ↑(B.signedBead ((a, a), f.2))⁻¹ * B.merge a b (B.signedBead f * x) := by
    rw [heq, Units.inv_mul_cancel_left]
  rw [this, signedBead_inv]
  refine mul_mem (signedBead_mem _ (Finset.mem_erase.2 ⟨hab, ha⟩) (Finset.mem_erase.2 ⟨hab, ha⟩))
    (B.supp_mono (by simp [Finset.insert_eq_of_mem, ha, hab]) (B.merge_mem_supp hab
      (mul_mem (signedBead_mem f ?_ ?_) hxS)))
  · rcases hf with h | h <;> simp [h, ha, hb]
  · rcases hf with h | h <;> simp [h, ha, hb]

/-- Beads between two merged legs become inverse ribbon elements, modulo the core. -/
theorem exists_merge_between : ∀ (L : List ((ι × ι) × Bool)) {a b c c' : ι} {S : Finset ι} {x : A},
    a ≠ b → a ∈ S → b ∈ S → c ∉ S → c' ∉ S → c ≠ c' →
      (∀ f ∈ L, f.1 = (a, b) ∨ f.1 = (b, a)) → x ∈ B.core → x ∈ B.supp S →
      ∃ y ∈ B.core, y ∈ B.supp (S.erase b) ∧ B.merge a b (B.beadProd L * x) =
        B.beadProd (L.map (mapBead (renameLeg a b))) * y
  | [], a, b, c, c', S, x, hab, ha, _, _, _, _, _, hx, hxS => by
    refine ⟨B.merge a b x, B.merge_mem_core hab hx, B.supp_mono ?_ (B.merge_mem_supp hab hxS),
      by simp⟩
    simp [Finset.insert_eq_of_mem, ha, hab]
  | f :: L, a, b, c, c', S, x, hab, ha, hb, hc, hc', hcc, hL, hx, hxS => by
    have hac : a ≠ c := fun h ↦ hc (h ▸ ha)
    have hbc : b ≠ c := fun h ↦ hc (h ▸ hb)
    have hf := hL f List.mem_cons_self
    have hL' : ∀ g ∈ L, g.1 = (a, b) ∨ g.1 = (b, a) := fun g hg ↦ hL g (List.mem_cons_of_mem _ hg)
    have hLSS : LiesIn S L := fun g hg ↦ by
      rcases hL' g hg with h | h <;> simp [h, ha, hb]
    have hfS : f.1.1 ∈ S ∧ f.1.2 ∈ S := by
      rcases hf with h | h <;> simp [h, ha, hb]
    have hfab : f.1.1 ∈ ({a, b} : Finset ι) ∧ f.1.2 ∈ ({a, b} : Finset ι) := by
      rcases hf with h | h <;> simp [h]
    set L' := L.map (mapBead (renameLeg c b)) with hL'def
    have hne : ∀ g ∈ L, g.1.1 ≠ c ∧ g.1.2 ≠ c := fun g hg ↦ by
      rcases hL' g hg with h | h <;> simp [h, hac, hbc]
    have hL'ac : ∀ g ∈ L', g.1 = (a, c) ∨ g.1 = (c, a) := fun g hg ↦ by
      obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
      rcases hL' g' hg' with h | h <;> simp [mapBead, renameLeg, h, hab]
    set U := insert c S
    have hU : ∀ g ∈ L', g.1.1 ∈ U ∧ g.1.2 ∈ U := fun g hg ↦ by
      rcases hL'ac g hg with h | h <;> simp [U, h, ha]
    -- split the leg `b` through the spare leg `c`
    have e₁ : B.merge a b (B.beadProd (f :: L) * x) =
        B.merge a c (B.merge a b (B.beadProd (f :: L') * B.merge c b x)) := by
      rw [beadProd_cons, beadProd_cons, Units.val_mul, Units.val_mul, mul_assoc, mul_assoc,
        merge_mul_eq_split hab hac hbc (signedBead_mem f hfab.1 hfab.2)
          (by simp [hac.symm, hbc.symm]) (mul_mem (B.beadProd_mem hLSS).1 hxS) hc,
        B.merge_mul_right _ hbc.symm hxS hc, merge_beadProd hbc.symm hne]
    -- move the first bead to the end
    have hxU : B.merge c b x ∈ B.supp U := B.supp_mono
      (Finset.insert_subset_insert _ (Finset.erase_subset _ _)) (B.merge_mem_supp hbc.symm hxS)
    obtain ⟨x₁, hx₁, hx₁U, e₂⟩ := B.exists_of_perm (S := U) (L := f :: L') (L' := L' ++ [f])
      (List.perm_append_singleton f L').symm
      (fun g hg ↦ by
        rcases List.mem_cons.1 hg with rfl | hg
        · exact ⟨Finset.mem_insert_of_mem hfS.1, Finset.mem_insert_of_mem hfS.2⟩
        · exact hU g hg) (B.merge_mem_core hbc.symm hx) hxU
    obtain ⟨x₂, hx₂, hx₂U, e₃⟩ := exists_merge_crossing (c := c') f hab
      (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb)
      (by simp [hc', hcc.symm]) hf hx₁ hx₁U
    have hP : (B.beadProd L' : A) ∈ B.supp {a, c} := (B.beadProd_mem fun g hg ↦ by
      rcases hL'ac g hg with h | h <;> simp [h]).1
    set g : (ι × ι) × Bool := ((a, a), f.2)
    have haU : a ∈ U.erase b := Finset.mem_erase.2 ⟨hab, Finset.mem_insert_of_mem ha⟩
    have hcU : c ∈ U.erase b := Finset.mem_erase.2 ⟨hbc.symm, Finset.mem_insert_self _ _⟩
    obtain ⟨x₃, hx₃, hx₃U, e₄⟩ := B.exists_of_perm (S := U.erase b) (L := L' ++ [g])
      (L' := g :: L') (List.perm_append_singleton g L')
      (fun h hh ↦ by
        rcases List.mem_append.1 hh with hh | hh
        · rcases hL'ac h hh with e | e <;> simp only [e] <;>
            first | exact ⟨haU, hcU⟩ | exact ⟨hcU, haU⟩
        · rw [List.mem_singleton.1 hh]; exact ⟨haU, haU⟩) hx₂ hx₂U
    obtain ⟨y, hy, hyS, e₅⟩ := exists_merge_between L' (a := a) (b := c) (c := b) (c' := c')
      (S := U.erase b) hac haU hcU (by simp) (by simp [U, hc', hcc.symm])
      (fun h ↦ hc' (h ▸ hb)) hL'ac hx₃ hx₃U
    refine ⟨y, hy, B.supp_mono ?_ hyS, ?_⟩
    · intro z hz
      simp only [U, Finset.mem_erase, Finset.mem_insert] at hz ⊢
      tauto
    rw [e₁, e₂, beadProd_append, Units.val_mul, beadProd_cons, beadProd_nil, mul_one, mul_assoc,
      B.merge_mul_left _ hab hP (by simp [hab.symm, hbc]), e₃, ← mul_assoc,
      show (B.beadProd L' : A) * B.signedBead g = B.beadProd (L' ++ [g]) by simp, e₄,
      beadProd_cons, Units.val_mul, mul_assoc,
      B.merge_mul_left (S := ({a} : Finset ι)) _ hac
        (signedBead_mem g (by simp [g]) (by simp [g])) (by simp [hac.symm]), e₅]
    have hmap : L'.map (mapBead (renameLeg a c)) = L.map (mapBead (renameLeg a b)) := by
      rw [hL'def, List.map_map]
      refine List.map_congr_left fun h hh ↦ ?_
      rcases hL' h hh with e | e <;> simp [mapBead, renameLeg, e, hab, hac]
    have hfg : mapBead (renameLeg a b) f = g := by
      obtain ⟨p, e⟩ := f
      rcases hf with h | h <;> simp only at h <;> simp [mapBead, renameLeg, g, h]
    rw [List.map_cons, hfg, beadProd_cons, Units.val_mul, hmap, mul_assoc]
termination_by L => L.length
decreasing_by simp

/-- Merging two legs pushes the signed numbers of beads forward. -/
theorem InClass.merge {M : ι × ι →₀ ℤ} {a b c c' : ι} {y : A} (h : B.InClass S M y) (hab : a ≠ b)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∉ S) (hc' : c' ∉ S) (hcc : c ≠ c') :
    B.InClass (S.erase b) (M.mapDomain (Prod.map (renameLeg a b) (renameLeg a b)))
      (B.merge a b y) := by
  classical
  obtain ⟨L, hL, hM, x, hx, hxS, rfl⟩ := h
  let hasB : (ι × ι) × Bool → Bool := fun f ↦ decide (f.1.1 = b ∨ f.1.2 = b)
  let between : (ι × ι) × Bool → Bool := fun f ↦ decide (f.1 = (a, b) ∨ f.1 = (b, a))
  set L₀ := L.filter fun f ↦ !hasB f with hL₀
  set L₁ := (L.filter hasB).filter between with hL₁
  set L₂ := (L.filter hasB).filter fun f ↦ !between f with hL₂
  have hperm : L.Perm (L₀ ++ (L₁ ++ L₂)) :=
    ((List.filter_append_perm hasB L).symm.trans List.perm_append_comm).trans
      ((List.filter_append_perm between _).symm.append_left L₀)
  obtain ⟨x₁, hx₁, hx₁S, e⟩ := B.exists_of_perm hperm hL hx hxS
  have h₂ : ∀ f ∈ L₂, f.1.1 ≠ a ∧ f.1.2 ≠ a := fun f hf ↦ by
    simp only [hL₂, hasB, between, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, not_or] at hf
    obtain ⟨⟨-, hfb⟩, h₁, h₂⟩ := hf
    obtain ⟨⟨p, q⟩, s⟩ := f
    simp only [Prod.mk.injEq, not_and] at hfb h₁ h₂ ⊢
    refine ⟨fun hp ↦ ?_, fun hq ↦ ?_⟩
    · exact hfb.elim (fun h ↦ hab (hp.symm.trans h)) fun h ↦ h₁ hp h
    · exact hfb.elim (fun h ↦ h₂ h hq) fun h ↦ hab (hq.symm.trans h)
  have hL₂' : LiesIn (S.erase a) L₂ := fun f hf ↦
    have hfL := hL f (List.mem_of_mem_filter (List.mem_of_mem_filter hf))
    ⟨Finset.mem_erase.2 ⟨(h₂ f hf).1, hfL.1⟩, Finset.mem_erase.2 ⟨(h₂ f hf).2, hfL.2⟩⟩
  have hL₀' : LiesIn (S.erase b) L₀ := fun f hf ↦ by
    simp only [hL₀, hasB, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not,
      not_or] at hf
    exact ⟨Finset.mem_erase.2 ⟨hf.2.1, (hL f hf.1).1⟩, Finset.mem_erase.2 ⟨hf.2.2, (hL f hf.1).2⟩⟩
  have hP₂ := B.beadProd_mem (L := L₂) (S := S) fun f hf ↦
    ⟨Finset.mem_of_mem_erase (hL₂' f hf).1, Finset.mem_of_mem_erase (hL₂' f hf).2⟩
  set x₂ : A := B.beadProd L₂ * x₁ * ↑(B.beadProd L₂)⁻¹
  obtain ⟨y₁, hy₁, hy₁S, e₁⟩ := exists_merge_between L₁ hab ha hb hc hc' hcc
    (fun f hf ↦ by simpa [hL₁, between] using (List.mem_filter.1 hf).2)
    (conj_beadProd_mem L₂ hx₁).1 (mul_mem (mul_mem hP₂.1 hx₁S) hP₂.2)
  set φ := renameLeg a b
  have hmap : ∀ f, f.1.1 ∈ S → f.1.2 ∈ S →
      (mapBead φ f).1.1 ∈ S.erase b ∧ (mapBead φ f).1.2 ∈ S.erase b := fun f h₁ h₂ ↦ by
    refine ⟨?_, ?_⟩ <;> simp only [mapBead, φ, renameLeg, Prod.map_fst, Prod.map_snd] <;>
      split_ifs with h <;> simp [Finset.mem_erase, hab, ha, h, h₁, h₂]
  have hL₁₂ : LiesIn (S.erase b) (L₂.map (mapBead φ)) := fun f hf ↦ by
    obtain ⟨f', hf', rfl⟩ := List.mem_map.1 hf
    have := hL f' (List.mem_of_mem_filter (List.mem_of_mem_filter hf'))
    exact hmap f' this.1 this.2
  refine ⟨L₀ ++ (L₁ ++ L₂).map (mapBead φ), ?_, ?_,
    ↑(B.beadProd (L₂.map (mapBead φ)))⁻¹ * y₁ * B.beadProd (L₂.map (mapBead φ)),
    (conj_beadProd_mem _ hy₁).2,
    mul_mem (mul_mem (B.beadProd_mem hL₁₂).2 hy₁S) (B.beadProd_mem hL₁₂).1, ?_⟩
  · intro f hf
    rcases List.mem_append.1 hf with hf | hf
    · exact hL₀' f hf
    · obtain ⟨f', hf', rfl⟩ := List.mem_map.1 hf
      have : f' ∈ L := hperm.mem_iff.2 (List.mem_append_right _ hf')
      exact hmap f' (hL f' this).1 (hL f' this).2
  · rw [← hM, numBeads_perm hperm, numBeads_append, numBeads_append, numBeads_map,
      Finsupp.mapDomain_add]
    congr 1
    rw [← numBeads_map]
    refine congrArg numBeads (((List.map_congr_left fun f hf ↦ ?_).trans (List.map_id L₀)).symm)
    obtain ⟨h₁, h₂⟩ := hL₀' f hf
    obtain ⟨⟨p, q⟩, e⟩ := f
    simp only [id_eq, mapBead, φ, Prod.map_apply, renameLeg, Finset.ne_of_mem_erase h₁,
      Finset.ne_of_mem_erase h₂, if_false]
  · rw [e, show (B.beadProd (L₀ ++ (L₁ ++ L₂)) : A) * x₁ =
        B.beadProd L₀ * ((B.beadProd L₁ : A) * x₂ * B.beadProd L₂) by simp [x₂, mul_assoc],
      B.merge_mul_left _ hab (B.beadProd_mem hL₀').1 (by simp),
      B.merge_mul_right _ hab (B.beadProd_mem hL₂').1 (by simp), e₁, merge_beadProd hab h₂]
    simp [mul_assoc, List.map_append, φ]

end Canon.BeadLegs

end
