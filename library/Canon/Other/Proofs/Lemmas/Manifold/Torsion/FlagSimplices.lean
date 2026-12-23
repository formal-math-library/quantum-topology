import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FlagCount
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.BarycentreRegions

/-!
# The simplices of a barycentric subdivision as flags

Let the vertices of a subdivision be at the barycentres of the faces `F v` and let its simplices be
the chains of them. Then the flags of faces that end in an upward closed set are the simplices with
a vertex at a face of the set, a flag going to the simplex on the barycentres of its faces. At the
barycentre of that simplex the greatest coordinates are those of the first face of the flag.

## Main definitions

* `Canon.EndingFlag.simplexOf`: the simplex of a flag.

## Main results

* `Canon.EndingFlag.simplexOf_injective`, `Canon.EndingFlag.exists_simplexOf_eq`
* `Canon.EndingFlag.mem_first_of_forall_le`
-/

noncomputable section

open Finset Function

namespace Canon.EndingFlag

open scoped Classical

variable {V W ι : Type*} [Fintype W] {face : ι → Finset V} {F : W → Finset V} {q : ι → Prop}
  {m : ℕ}

/-- The vertices at the faces of a flag. -/
def simplexOf (F : W → Finset V) (f : EndingFlag (fun r s => face r ⊂ face s) q m) : Finset W :=
  univ.filter fun v => ∃ j, F v = face (f.seq rfl j)

variable {f : EndingFlag (fun r s => face r ⊂ face s) q m}

theorem mem_simplexOf {v : W} : v ∈ simplexOf F f ↔ ∃ j, F v = face (f.seq rfl j) := by
  simp [simplexOf]

theorem face_seq_strictMono : StrictMono fun j => face (f.seq rfl j) := by
  have : IsTrans ι fun r s => face r ⊂ face s := ⟨fun _ _ _ => ssubset_trans⟩
  exact fun i j h => isFlagFor_iff_liftFun.1 (f.isFlagFor_seq rfl) i j h

/-- Each vertex of the simplex of a flag is at a face between the first and the last. -/
theorem first_subset_of_mem {v : W} (hv : v ∈ simplexOf F f) :
    face f.first ⊆ F v ∧ F v ⊆ face f.last := by
  obtain ⟨j, hj⟩ := mem_simplexOf.1 hv
  rw [hj, ← f.seq_zero rfl, ← f.seq_last rfl]
  exact ⟨face_seq_strictMono.monotone (Fin.zero_le j), face_seq_strictMono.monotone (Fin.le_last j)⟩

/-- The simplex of a flag is a chain. -/
theorem subset_or_subset_of_mem {v w : W} (hv : v ∈ simplexOf F f) (hw : w ∈ simplexOf F f) :
    F v ⊆ F w ∨ F w ⊆ F v := by
  obtain ⟨i, hi⟩ := mem_simplexOf.1 hv
  obtain ⟨j, hj⟩ := mem_simplexOf.1 hw
  rw [hi, hj]
  exact (le_total i j).imp (fun h => face_seq_strictMono.monotone h)
    fun h => face_seq_strictMono.monotone h

variable (hrange : ∀ r, ∃ v, F v = face r)
include hrange

theorem simplexOf_nonempty : (simplexOf F f).Nonempty :=
  (hrange (f.seq rfl 0)).elim fun v hv => ⟨v, mem_simplexOf.2 ⟨0, hv⟩⟩

theorem exists_mem_first : ∃ v ∈ simplexOf F f, F v = face f.first :=
  (hrange f.first).elim fun v hv => ⟨v, mem_simplexOf.2 ⟨0, by rw [f.seq_zero rfl, hv]⟩, hv⟩

theorem image_simplexOf :
    (simplexOf F f).image F = univ.image fun j => face (f.seq rfl j) := by
  ext s
  simp only [mem_image, mem_simplexOf, mem_univ, true_and]
  constructor
  · rintro ⟨v, ⟨j, hj⟩, rfl⟩
    exact ⟨j, hj.symm⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨v, hv⟩ := hrange (f.seq rfl j)
    exact ⟨v, ⟨j, hv⟩, hv⟩

variable (hF : Injective F)
include hF

theorem card_simplexOf : (simplexOf F f).card = f.deg + 1 := by
  rw [← card_image_of_injective _ hF, image_simplexOf hrange,
    card_image_of_injective _ face_seq_strictMono.injective, card_univ, Fintype.card_fin]

/-- Different flags have different simplices. -/
theorem simplexOf_injective (hface : Injective face) :
    Injective (simplexOf F : EndingFlag (fun r s => face r ⊂ face s) q m → Finset W) := by
  intro f g h
  have hd : f.deg = g.deg := by
    have h1 := congrArg Finset.card h
    rw [card_simplexOf hrange hF, card_simplexOf hrange hF] at h1
    omega
  refine ext_seq rfl hd.symm (hface.comp_left ?_)
  have hg : StrictMono fun j => face (g.seq hd.symm j) := by
    have : IsTrans ι fun r s => face r ⊂ face s := ⟨fun _ _ _ => ssubset_trans⟩
    exact fun i j hij => isFlagFor_iff_liftFun.1 (g.isFlagFor_seq hd.symm) i j hij
  refine (face_seq_strictMono.range_inj hg).1 ?_
  have himg := congrArg (Finset.image F) h
  rw [image_simplexOf hrange, image_simplexOf hrange] at himg
  have hcoe := congrArg (fun s : Finset (Finset V) => (s : Set (Finset V))) himg
  simp only [coe_image, coe_univ, Set.image_univ] at hcoe
  rw [hcoe]
  have e : (fun j => face (g.seq hd.symm j)) =
      (fun j => face (g.seq rfl j)) ∘ Fin.cast (congrArg (· + 1) hd) := rfl
  rw [e]
  exact ((finCongr (congrArg (· + 1) hd)).surjective.range_comp fun j => face (g.seq rfl j)).symm

omit hrange in
/-- A chain with a vertex at a face of an upward closed set is the simplex of a flag that ends
there. -/
theorem exists_simplexOf_eq (hface : Injective face) (hm : ∀ r, (face r).card ≤ m + 1)
    (hne : ∀ v, (F v).Nonempty)
    (hq : ∀ {r s}, q r → face r ⊂ face s → q s) (hsurj : ∀ v, ∃ r, face r = F v)
    {s : Finset W} (hc : ∀ v ∈ s, ∀ w ∈ s, F v ⊆ F w ∨ F w ⊆ F v)
    (hs : ∃ v ∈ s, ∃ r, face r = F v ∧ q r) :
    ∃ f : EndingFlag (fun r s => face r ⊂ face s) q m, simplexOf F f = s := by
  obtain ⟨v₀, hv₀, r₀, hr₀, hqr⟩ := hs
  choose ρ hρ using hsurj
  have hinj : Set.InjOn (fun v => (F v).card) (s : Set W) := fun v hv w hw h =>
    hF ((hc v hv w hw).elim (fun hs => eq_of_subset_of_card_le hs h.ge)
      fun hs => (eq_of_subset_of_card_le hs h.le).symm)
  set t := s.image fun v => (F v).card with ht
  have htc : t.card = s.card := card_image_of_injOn hinj
  obtain ⟨k, hk⟩ : ∃ k, t.card = k + 1 :=
    ⟨t.card - 1, by have := card_pos.2 ⟨v₀, hv₀⟩; omega⟩
  let e := t.orderEmbOfFin hk
  choose w hws hwe using fun j => mem_image.1 (t.orderEmbOfFin_mem hk j)
  have hkm : k ≤ m := by
    have htm : t ⊆ Finset.Icc 1 (m + 1) := fun n hn => by
      obtain ⟨v, -, rfl⟩ := mem_image.1 hn
      exact Finset.mem_Icc.2 ⟨(hne v).card_pos, hρ v ▸ hm (ρ v)⟩
    have := card_le_card htm
    simp only [Nat.card_Icc] at this
    omega
  have hlt : ∀ i j, i < j → F (w i) ⊂ F (w j) := fun i j hij => by
    have h1 : (F (w i)).card < (F (w j)).card := by
      rw [hwe, hwe]; exact (t.orderEmbOfFin hk).strictMono hij
    refine ((hc _ (hws i) _ (hws j)).resolve_right fun h => ?_).ssubset_of_ne
      fun h => h1.ne (congrArg Finset.card h)
    exact (card_le_card h).not_gt h1
  have hall : ∀ v ∈ s, ∃ j, w j = v := fun v hv => by
    have hv' : (F v).card ∈ Set.range (t.orderEmbOfFin hk) := by
      rw [range_orderEmbOfFin]; exact mem_image_of_mem _ hv
    obtain ⟨j, hj⟩ := hv'
    exact ⟨j, hinj (hws j) hv ((hwe j).trans hj)⟩
  have hflag : IsFlagFor (fun r s => face r ⊂ face s) (ρ ∘ w) := fun j => by
    show face (ρ (w j.castSucc)) ⊂ face (ρ (w j.succ))
    rw [hρ, hρ]
    exact hlt _ _ Fin.castSucc_lt_succ
  have hlast : q ((ρ ∘ w) (Fin.last k)) := by
    obtain ⟨j, rfl⟩ := hall v₀ hv₀
    rcases (Fin.le_last j).eq_or_lt with h | h
    · subst h
      rwa [Function.comp_apply, hface ((hρ _).trans hr₀.symm)]
    · exact hq hqr (show face r₀ ⊂ face (ρ (w (Fin.last k))) by
        rw [hr₀, hρ]; exact hlt _ _ h)
  obtain ⟨f, hf, hseq⟩ := exists_seq_eq (q := q) hkm hflag hlast
  subst hf
  refine ⟨f, ext fun v => ?_⟩
  rw [mem_simplexOf]
  constructor
  · rintro ⟨j, hj⟩
    rw [hseq, Function.comp_apply, hρ] at hj
    rw [hF hj]
    exact hws j
  · intro hv
    obtain ⟨j, rfl⟩ := hall v hv
    exact ⟨j, by rw [hseq, Function.comp_apply, hρ]⟩

omit hF in
/-- At the barycentre of the simplex of a flag, in the coordinates of the faces, a greatest
coordinate is one of the first face. -/
theorem mem_first_of_forall_le [Fintype V] [DecidableEq V] [DecidableEq W]
    (hne : ∀ v, (F v).Nonempty) {i : V}
    (hmax : ∀ j, (∑ v, simplexBarycentre (simplexOf F f) v • simplexBarycentre (F v)) j ≤
      (∑ v, simplexBarycentre (simplexOf F f) v • simplexBarycentre (F v)) i) :
    i ∈ face f.first := by
  obtain ⟨v₀, hv₀, hF₀⟩ := exists_mem_first (F := F) (f := f) hrange
  obtain ⟨j, hj⟩ : (face f.first).Nonempty := hF₀ ▸ hne v₀
  by_contra hi
  have hw : ∀ v ∈ simplexOf F f, 0 < simplexBarycentre (simplexOf F f) v := fun v hv => by
    simp only [simplexBarycentre, if_pos hv]
    exact inv_pos.2 (Nat.cast_pos.2 (card_pos.2 ⟨v, hv⟩))
  have hpos : ∀ v, 0 < ((F v).card : ℝ)⁻¹ := fun v =>
    inv_pos.2 (Nat.cast_pos.2 (hne v).card_pos)
  have key : ∀ l, (∑ v, simplexBarycentre (simplexOf F f) v • simplexBarycentre (F v)) l =
      ∑ v ∈ simplexOf F f, simplexBarycentre (simplexOf F f) v *
        (if l ∈ F v then ((F v).card : ℝ)⁻¹ else 0) := fun l => by
    rw [Finset.sum_apply]
    refine (sum_subset (subset_univ _) fun v _ hv => ?_).symm.trans (sum_congr rfl fun v _ => ?_)
    · simp [simplexBarycentre, hv]
    · simp [simplexBarycentre]
  refine (hmax j).not_gt ?_
  rw [key, key]
  refine sum_lt_sum (fun v hv => mul_le_mul_of_nonneg_left ?_ (hw v hv).le)
    ⟨v₀, hv₀, mul_lt_mul_of_pos_left ?_ (hw v₀ hv₀)⟩
  · rw [if_pos ((first_subset_of_mem hv).1 hj)]
    split_ifs
    exacts [le_rfl, (hpos v).le]
  · rw [if_neg (hF₀ ▸ hi), if_pos (hF₀ ▸ hj)]
    exact hpos v₀

end Canon.EndingFlag

end
