/-
The class of words of virtual braids that a signed Gauss code gives.
-/
import Canon.Lemmas.Reidemeister.GaussCode
import Canon.Lemmas.Virtual.Word.NormalForm

/-!
# Closed virtual braids from signed Gauss codes

A signed Gauss code whose passages are put into slots of their own gives a product of contacts, one
for each crossing, followed by the permutation that leads from passage to passage.  The value of a
trace at this class depends only on the code up to the names of its crossings, and every value of a
trace is of this kind.

## Main definitions and results

* `Virtual.BraidWord.codeForm`: the class of words that a code gives.
* `Virtual.BraidWord.IsTrace.codeForm_congr`: it depends only on the code.
* `Virtual.BraidWord.IsTrace.exists_codeForm`: every class has the value of a code.
-/

open Braid BraidGroup MarkedWord Reidemeister

namespace Virtual.BraidWord

variable {n n' m m' : ℕ} {α : Type*} {f : ∀ n, Class n → α}

/-- The contact of the crossing `c` of a code, with the slots of the passages named by `e`. -/
def codeContact (G : GaussCode (Fin m)) (e : Fin m × Bool ≃ Fin n) (c : Fin m) :
    Bool × Fin n × Fin n :=
  (G.sgn c, e (c, !G.sgn c), e (c, G.sgn c))

/-- The contacts of the crossings of a code, with the slots of the passages named by `e`, followed
by the permutation of the slots that leads from each passage to the next one down the braid. -/
noncomputable def codeForm (G : GaussCode (Fin m)) (e : Fin m × Bool ≃ Fin n) : Class n :=
  form (List.ofFn (codeContact G e)) (e.permCongr G.nxt)⁻¹

/-- The slots of the contacts of a code are different. -/
theorem nodup_slots_codeContact (G : GaussCode (Fin m)) (e : Fin m × Bool ≃ Fin n) :
    (slots (List.ofFn (codeContact G e))).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun c hc => ?_, List.pairwise_ofFn.2 fun i j hij => ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
    simp [codeContact]
  · have h : ∀ a b, e (i, a) ≠ e (j, b) := fun a b h =>
      hij.ne (congrArg Prod.fst (e.injective h))
    simp [Function.onFun, List.disjoint_left, codeContact, h]

/-- The value of a trace at the class of a code does not depend on the names of the crossings and
the slots. -/
theorem IsTrace.codeForm_congr (hf : IsTrace f) {G : GaussCode (Fin m)} {G' : GaussCode (Fin m')}
    (h : G.Iso G') (e : Fin m × Bool ≃ Fin n) (e' : Fin m' × Bool ≃ Fin n') :
    f n (codeForm G e) = f n' (codeForm G' e') := by
  obtain ⟨ε, rfl⟩ := h
  obtain rfl : m = m' := Fin.equiv_iff_eq.1 ⟨ε⟩
  set h := e.symm.trans ((ε.prodCongr (Equiv.refl Bool)).trans e')
  have h1 : h.permCongr (e.permCongr G.nxt)⁻¹ = (e'.permCongr (G.map ε).nxt)⁻¹ := by
    refine Equiv.ext fun x => ?_
    change e' (ε.prodCongr (Equiv.refl Bool) (e.symm (e (G.nxt.symm (e.symm (e
      ((ε.prodCongr (Equiv.refl Bool)).symm (e'.symm x)))))))) = _
    rw [e.symm_apply_apply, e.symm_apply_apply]
    rfl
  have h2 : (List.ofFn (codeContact G e)).map (ren h) =
      List.ofFn (codeContact (G.map ε) e' ∘ ε) := by
    rw [List.map_ofFn]
    congr 1
    funext c
    simp [codeContact, ren, h]
  rw [codeForm, hf.form_congr h, h1, h2, codeForm, form, form,
    contactProd_perm (Equiv.Perm.ofFn_comp_perm ε _).symm (nodup_slots_codeContact _ _)]

/-- Every value of a trace is that of a code, up to strands without crossings. -/
theorem IsTrace.exists_codeForm (hf : IsTrace f) (x : Class n) :
    ∃ (m N : ℕ) (G : GaussCode (Fin m)) (e : Fin m × Bool ≃ Fin N),
      f n x = (BraidWord.liftTrace^[G.loops] f) N (codeForm G e) := by
  obtain ⟨w, rfl⟩ := mk_surjective x
  obtain ⟨P₀, g₀, hP₀, hw⟩ := exists_mk_eq_form w
  obtain ⟨N₀, P₁, g₁, hP₁, h1⟩ := hf.exists_nodup P₀ [] g₀ hP₀ List.nodup_nil
  obtain ⟨l, N, P, g, hP, hall, h2⟩ := hf.exists_full P₁ g₁ hP₁
  rw [List.append_nil] at h1
  -- the passages of the crossings are the slots of the contacts
  have hget : ∀ q : Fin N, ∃ i : Fin P.length, q = (P.get i).2.1 ∨ q = (P.get i).2.2 := fun q => by
    obtain ⟨c, hc, hq⟩ := List.mem_flatMap.1 (hall q)
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hc
    exact ⟨i, by simpa using hq⟩
  have hcard : Fintype.card (Fin P.length × Bool) = Fintype.card (Fin N) := by
    have h3 : (slots P).toFinset = Finset.univ := Finset.eq_univ_iff_forall.2 fun q =>
      List.mem_toFinset.2 (hall q)
    rw [← Finset.card_univ (α := Fin N), ← h3, List.toFinset_card_of_nodup hP]
    simp [slots]
  let j : Fin P.length × Bool → Fin N := fun p =>
    if p.2 = (P.get p.1).1 then (P.get p.1).2.2 else (P.get p.1).2.1
  have hj : Function.Surjective j := fun q => by
    obtain ⟨i, hq | hq⟩ := hget q
    · exact ⟨(i, !(P.get i).1), by simp [j, hq]⟩
    · exact ⟨(i, (P.get i).1), by simp [j, hq]⟩
  let e : Fin P.length × Bool ≃ Fin N :=
    Equiv.ofBijective j ((Fintype.bijective_iff_surjective_and_card j).2 ⟨hj, hcard⟩)
  refine ⟨P.length, N, ⟨e.permCongr.symm g⁻¹, fun c => (P.get c).1, l⟩, e, ?_⟩
  have h3 : codeContact ⟨e.permCongr.symm g⁻¹, fun c => (P.get c).1, l⟩ e = P.get :=
    funext fun c => Prod.ext rfl (Prod.ext (if_neg (Bool.not_ne_self _)) (if_pos rfl))
  rw [hw, h1, h2, codeForm, h3, List.ofFn_get, Equiv.apply_symm_apply, inv_inv]

end Virtual.BraidWord
