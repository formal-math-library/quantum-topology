import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FlagFaces
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SimplicialCells
import Mathlib.GroupTheory.Perm.Fin

/-!
# Flags as simplices

When each face is sent to a vertex, injectively, the incidence numbers of the flags are those of
the simplices on their vertices up to a sign of each flag, that of the permutation which lists its
vertices in increasing order.

## Main results

* `Canon.simplexIncidence_image`
* `Canon.EndingFlag.exists_sign_simplexIncidence`
-/

noncomputable section

open Finsupp Finset Equiv

namespace Canon

variable {V : Type} [LinearOrder V]

/-- The permutation that takes each place of a listing to the place in increasing order. -/
def listingPerm {k : ℕ} (f : Fin (k + 1) → V) (hf : Function.Injective f) :
    Perm (Fin (k + 1)) :=
  Equiv.ofBijective
    (fun j => ((univ.image f).orderIsoOfFin (k := k + 1)
      (by rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin])).symm
      ⟨f j, mem_image_of_mem f (mem_univ j)⟩)
    (Finite.injective_iff_bijective.1 fun i j h =>
      hf (congrArg Subtype.val (((univ.image f).orderIsoOfFin _).symm.injective h)))

/-- The listing is the increasing one after the permutation. -/
theorem orderEmbOfFin_listingPerm {k : ℕ} {f : Fin (k + 1) → V} (hf : Function.Injective f)
    (hk : (univ.image f).card = k + 1) (j : Fin (k + 1)) :
    (univ.image f).orderEmbOfFin hk (listingPerm f hf j) = f j := by
  rw [← Finset.coe_orderIsoOfFin_apply]
  exact congrArg Subtype.val (((univ.image f).orderIsoOfFin hk).apply_symm_apply
    ⟨f j, mem_image_of_mem f (mem_univ j)⟩)

/-- The incidence of a facet of a listing is the sign of its place times the signs of the two
listings. -/
theorem simplexIncidence_image {k : ℕ} {f : Fin (k + 2) → V} (hf : Function.Injective f)
    {g : Fin (k + 1) → V} (hg : Function.Injective g) (j : Fin (k + 2))
    (hgf : g = f ∘ j.succAbove) :
    simplexIncidence (univ.image g) (univ.image f) =
      (Perm.sign (listingPerm g hg) : ℤ) * Perm.sign (listingPerm f hf) * (-1) ^ (j : ℕ) := by
  subst hgf
  have hS : (univ.image f).card = k + 2 := by
    rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin]
  have hR : (univ.image (f ∘ j.succAbove)).card = k + 1 := by
    rw [card_image_of_injective _ hg, card_univ, Fintype.card_fin]
  set π := listingPerm f hf
  set π' := listingPerm (f ∘ j.succAbove) hg
  set e := (univ.image f).orderEmbOfFin hS
  have herase : (univ.image f).erase (f j) = univ.image (f ∘ j.succAbove) := by
    rw [← image_image, Fin.image_succAbove_univ, compl_singleton, image_erase hf]
  -- the increasing listing of the facet skips the place of the vertex left out
  have hface : ⇑((univ.image (f ∘ j.succAbove)).orderEmbOfFin hR) = e ∘ (π j).succAbove := by
    refine (orderEmbOfFin_unique hR (fun i => ?_)
      (e.strictMono.comp (Fin.strictMono_succAbove _))).symm
    rw [← herase, mem_erase, Function.comp_apply]
    refine ⟨fun h => Fin.succAbove_ne (π j) i (e.injective ?_), orderEmbOfFin_mem _ _ _⟩
    rw [h]
    exact (orderEmbOfFin_listingPerm hf hS j).symm
  have hπ : ∀ i, π (j.succAbove i) = (π j).succAbove (π' i) := fun i => e.injective <|
    (orderEmbOfFin_listingPerm hf hS _).trans <|
      (orderEmbOfFin_listingPerm hg hR i).symm.trans (congrFun hface _)
  have hdecomp : π = ((π j).cycleRange).symm *
      (Perm.decomposeFin.symm (0, π') * j.cycleRange) := by
    refine Equiv.ext fun i => ?_
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨i, rfl⟩
    · simp [Perm.mul_apply, Fin.cycleRange_self, Perm.decomposeFin_symm_apply_zero,
        Fin.cycleRange_symm_zero]
    · simp [Perm.mul_apply, Fin.cycleRange_succAbove, Perm.decomposeFin_symm_apply_succ,
        Fin.cycleRange_symm_succ, hπ]
  have hsign : (Perm.sign π : ℤ) = (-1) ^ ((π j : Fin (k + 2)) : ℕ) * Perm.sign π' *
      (-1) ^ (j : ℕ) := by
    rw [congrArg Perm.sign hdecomp]
    simp [Perm.sign_mul, Perm.sign_symm, Fin.sign_cycleRange, Perm.decomposeFin.symm_sign,
      mul_assoc]
  rw [simplexIncidence_eq_sum hS, Finset.sum_eq_single (π j) (fun p _ hp => if_neg fun h => ?_)
    (by simp), if_pos (by rw [orderEmbOfFin_listingPerm, herase]), hsign]
  · have hu : ((Perm.sign π' : ℤˣ) : ℤ) * (Perm.sign π' : ℤˣ) = 1 := by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    have hj : ((-1 : ℤ) ^ (j : ℕ)) * (-1) ^ (j : ℕ) = 1 := by
      rw [← mul_pow]; simp
    linear_combination
      (-((-1 : ℤ) ^ ((π j : Fin (k + 2)) : ℕ)) * (-1) ^ (j : ℕ) * (-1) ^ (j : ℕ)) * hu -
        (-1 : ℤ) ^ ((π j : Fin (k + 2)) : ℕ) * hj
  · refine hp (e.injective ?_)
    rw [show e (π j) = f j from orderEmbOfFin_listingPerm hf hS j]
    by_contra hne
    have := h.trans herase.symm
    refine notMem_erase (e p) (univ.image f) ?_
    rw [this]
    exact mem_erase.2 ⟨hne, orderEmbOfFin_mem _ _ _⟩

namespace EndingFlag

variable {ι : Type*} {lt : ι → ι → Prop} {q : ι → Prop} {m : ℕ}

/-- When the faces are sent to vertices injectively and have ranks that increase along the order,
the incidence numbers of the flags are those of the simplices on their vertices up to a sign of
each flag. -/
theorem exists_sign_simplexIncidence [IsTrans ι lt] {v : ι → V} (hv : Function.Injective v)
    {dim : ι → ℕ} (hdim : ∀ {r s}, lt r s → dim r < dim s) :
    ∃ η : EndingFlag lt q m → ℤˣ, ∀ r s : EndingFlag lt q m, s.deg = r.deg + 1 →
      simplexIncidence (univ.image (v ∘ r.seq rfl)) (univ.image (v ∘ s.seq rfl)) =
        (η r : ℤ) * η s * incidence r s := by
  have hlt : ∀ {k : ℕ} {r : EndingFlag lt q m} (hr : r.deg = k), StrictMono (dim ∘ r.seq hr) :=
    fun hr => fun i j hij => hdim (isFlagFor_iff_liftFun.1 (isFlagFor_seq _ hr) i j hij)
  have hinj : ∀ {k : ℕ} {r : EndingFlag lt q m} (hr : r.deg = k),
      Function.Injective (v ∘ r.seq hr) :=
    fun hr => hv.comp (Function.Injective.of_comp (hlt hr).injective)
  let η k (r : EndingFlag lt q m) (hr : r.deg = k) : ℤˣ :=
    Perm.sign (listingPerm (v ∘ r.seq hr) (hinj hr))
  refine ⟨fun r => η r.deg r rfl, fun r s hs => ?_⟩
  have hcast : ∀ {k} (h : s.deg = k), η s.deg s rfl = η k s h ∧
      univ.image (v ∘ s.seq rfl) = univ.image (v ∘ s.seq h) := by
    intro k h; subst h; exact ⟨rfl, rfl⟩
  classical
  obtain ⟨hη, himage⟩ := hcast hs
  rw [himage, show ((η s.deg s rfl : ℤˣ) : ℤ) = η (r.deg + 1) s hs by rw [hη],
    incidence_eq rfl hs]
  by_cases hj : ∃ j : Fin (r.deg + 2), r.seq rfl = s.seq hs ∘ j.succAbove
  · obtain ⟨j, hj⟩ := hj
    rw [simplexIncidence_image (hinj hs) (hinj rfl) j (by rw [hj]; rfl)]
    congr 1
    -- the coefficient of the boundary at the face without place `j`
    have hother : ∀ i : Fin (r.deg + 2), s.seq hs ∘ i.succAbove = r.seq rfl → i = j :=
        fun i hi => by
      by_contra hne
      obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
      have := congrFun (hi.trans hj) l
      simp only [Function.comp_apply, hl] at this
      exact Fin.succAbove_ne j l ((Function.Injective.of_comp (hinj hs)) this).symm
    have hsum : flagBoundary (fun _ _ => (1 : ℤ)) r.deg (single (s.seq hs) 1) (r.seq rfl) =
        ∑ i : Fin (r.deg + 2), single (s.seq hs ∘ i.succAbove) ((-1 : ℤ) ^ (i : ℕ))
          (r.seq rfl) := by
      rw [Fin.sum_univ_succ]
      simp [flagBoundary_single, Fin.succAbove_zero, Fin.tail_def, Function.comp_def]
    rw [hsum, Finset.sum_eq_single j (fun i _ hi => single_eq_of_ne fun e => hi (hother i e.symm))
      (by simp), hj, single_eq_same]
  · push Not at hj
    rw [show flagBoundary (fun _ _ => (1 : ℤ)) r.deg (single (s.seq hs) 1) (r.seq rfl) = 0 from
      of_not_not fun h => (exists_succAbove_of_flagBoundary_ne_zero h).elim hj, mul_zero]
    by_contra h
    obtain ⟨u, hu, he⟩ := exists_erase_of_simplexIncidence_ne_zero h
    obtain ⟨j, -, rfl⟩ := mem_image.1 hu
    -- both listings increase in rank, so they agree
    have hset : univ.image (s.seq hs ∘ j.succAbove) = univ.image (r.seq rfl) := by
      refine image_injective hv ?_
      rw [image_image, image_image, ← he, ← Function.comp_assoc, ← image_image (g := v ∘ s.seq hs),
        Fin.image_succAbove_univ, compl_singleton, image_erase (hinj hs)]
    have hdimeq : dim ∘ (s.seq hs ∘ j.succAbove) = dim ∘ r.seq rfl := by
      refine (((hlt hs).comp (Fin.strictMono_succAbove j)).range_inj (hlt rfl)).1 ?_
      have := congrArg (fun t : Finset ι => dim '' (t : Set ι)) hset
      simp only [coe_image, coe_univ, Set.image_univ, ← Set.range_comp] at this
      exact this
    refine hj j (funext fun l => ?_)
    obtain ⟨l', -, hl'⟩ := mem_image.1 (hset.ge (mem_image_of_mem _ (mem_univ l)))
    obtain rfl : l' = l := ((hlt hs).comp (Fin.strictMono_succAbove j)).injective <|
      (congrArg dim hl').trans (congrFun hdimeq l).symm
    exact hl'.symm

end EndingFlag

end Canon
