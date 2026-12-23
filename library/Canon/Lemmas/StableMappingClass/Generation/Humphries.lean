/-
The twists of handles and of neighbouring handles generate the stabiliser of the surface word.
-/
import Canon.Lemmas.StableMappingClass.Generation.Descent
import Canon.Lemmas.StableMappingClass.Twists.HandleTwist

/-!
# Generation of the stabiliser of the surface word

The moves on lists of handles are precomposition with the chain twists and the twists of handles.
As an automorphism that fixes the surface word carries the standard handles to a list related to
them by moves, it is a product of these twists.

## Main results

* `StableMappingClass.Generation.mem_of_twists_mem`: the twists of handles and of neighbouring
  handles generate.
-/

open FreeGroup

namespace StableMappingClass.Generation

open Surface Surface.Johnson Twists
open Torelli (HandleFree)

variable {g : ℕ}

/-- A position in a listed family. -/
theorem exists_ofFn_update {β : Type*} {F : Fin g → β} {L R : List β} {h : β}
    (hF : List.ofFn F = L ++ h :: R) :
    ∃ k : Fin g, (k : ℕ) = L.length ∧ F k = h ∧
      ∀ x, L ++ x :: R = List.ofFn (Function.update F k x) := by
  have hlen : L.length < g := by
    have := congrArg List.length hF
    simp only [List.length_ofFn, List.length_append, List.length_cons] at this
    omega
  refine ⟨⟨L.length, hlen⟩, rfl, ?_, fun x => ?_⟩
  · have := List.getElem_of_eq hF (i := L.length) (by simpa using hlen)
    simpa using this
  · have hset : L ++ x :: R = (List.ofFn F).set L.length x := by simp [hF]
    rw [hset]
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    simp [List.getElem_set, Function.update_apply, Fin.ext_iff, eq_comm]

/-- The images of the standard handles. -/
def handleImages (φ : wordStabilizer g) (i : Fin g) : HandleFree g × HandleFree g :=
  ((φ : MulAut (HandleFree g)) (genA i), (φ : MulAut (HandleFree g)) (genB i))

/-- The even chain twist is the first move. -/
theorem handleImages_mul_chainTwist_even (φ : wordStabilizer g) (k : Fin g) :
    handleImages (φ * chainTwist g (2 * (k : ℕ))) =
      Function.update (handleImages φ) k (moveA (handleImages φ k)) := by
  funext i
  simp only [handleImages, Subgroup.coe_mul, MulAut.mul_apply, genA, genB, chainTwist_even]
  rcases eq_or_ne i k with rfl | hi
  · simp [Function.update_self, moveA]
  · simp [hi, genA, genB, handleImages]

/-- The twist of a handle is the second move. -/
theorem handleImages_mul_handleTwist (φ : wordStabilizer g) (k : Fin g) :
    handleImages (φ * handleTwist g k) =
      Function.update (handleImages φ) k (moveB (handleImages φ k)) := by
  funext i
  simp only [handleImages, Subgroup.coe_mul, MulAut.mul_apply, genA, genB, handleTwist_of]
  rcases eq_or_ne i k with rfl | hi
  · simp [Function.update_self, moveB]
  · simp [hi, genA, genB, handleImages]

/-- The odd chain twist is the third move. -/
theorem handleImages_mul_chainTwist_odd (φ : wordStabilizer g) {k k' : Fin g}
    (h : (k' : ℕ) = k + 1) :
    handleImages (φ * chainTwist g (2 * (k : ℕ) + 1)) =
      Function.update (Function.update (handleImages φ) k
          (moveLeft (bridgeLoop (handleImages φ k) (handleImages φ k')) (handleImages φ k))) k'
        (moveRight (bridgeLoop (handleImages φ k) (handleImages φ k')) (handleImages φ k')) := by
  funext i
  simp only [handleImages, Subgroup.coe_mul, MulAut.mul_apply, genA, genB, chainTwist_odd h]
  have hne : k ≠ k' := fun e => by subst e; omega
  rcases (by tauto : i = k ∨ i = k' ∨ (i ≠ k ∧ i ≠ k')) with rfl | rfl | ⟨hi, hi'⟩
  · simp [Function.update_of_ne hne, moveLeft, bridgeLoop]
  · simp [hne.symm, moveRight, bridgeLoop]
  · simp [hi, hi', genA, genB, handleImages]

/-- An injective move of one handle carries products of twists to products of twists. -/
theorem exists_images_iff (K : Subgroup (wordStabilizer g))
    {m : HandleFree g × HandleFree g → HandleFree g × HandleFree g} (hm : Function.Injective m)
    {τ : Fin g → wordStabilizer g} (hτK : ∀ k, τ k ∈ K)
    (hτ : ∀ φ k, handleImages (φ * τ k) =
      Function.update (handleImages φ) k (m (handleImages φ k)))
    (L R : List (HandleFree g × HandleFree g)) (h : HandleFree g × HandleFree g) :
    (∃ φ ∈ K, List.ofFn (handleImages φ) = L ++ h :: R) ↔
      ∃ φ ∈ K, List.ofFn (handleImages φ) = L ++ m h :: R := by
  constructor
  · rintro ⟨φ, hφ, hF⟩
    obtain ⟨k, -, hk, hset⟩ := exists_ofFn_update hF
    exact ⟨φ * τ k, mul_mem hφ (hτK k), by rw [hτ, hk, hset]⟩
  · rintro ⟨φ, hφ, hF⟩
    obtain ⟨k, -, hk, hset⟩ := exists_ofFn_update hF
    refine ⟨φ * (τ k)⁻¹, mul_mem hφ (inv_mem (hτK k)), ?_⟩
    have hφ' := hτ (φ * (τ k)⁻¹) k
    rw [inv_mul_cancel_right] at hφ'
    have hh : handleImages (φ * (τ k)⁻¹) k = h := hm (by rw [← hk, hφ', Function.update_self])
    rw [hset, hφ', Function.update_idem, ← hh, Function.update_eq_self]

/-- Related lists are both or neither images of the standard handles under products of twists. -/
theorem exists_images_iff_of_related {K : Subgroup (wordStabilizer g)}
    (hA : ∀ k : Fin g, chainTwist g (2 * (k : ℕ)) ∈ K) (hB : ∀ k : Fin g, handleTwist g k ∈ K)
    (hC : ∀ k : ℕ, k + 1 < g → chainTwist g (2 * k + 1) ∈ K)
    {H H' : List (HandleFree g × HandleFree g)} (hH : Related H H') :
    (∃ φ ∈ K, List.ofFn (handleImages φ) = H) ↔ ∃ φ ∈ K, List.ofFn (handleImages φ) = H' := by
  induction hH with
  | refl H => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  | rel H H' hmove =>
    cases hmove with
    | twistA L R h =>
      refine exists_images_iff K (m := moveA) (fun x y hxy => ?_) hA
        handleImages_mul_chainTwist_even L R h
      simp only [moveA, Prod.mk.injEq] at hxy
      exact Prod.ext hxy.1 (mul_right_cancel (hxy.1 ▸ hxy.2))
    | twistB L R h =>
      refine exists_images_iff K (m := moveB) (fun x y hxy => ?_) hB
        handleImages_mul_handleTwist L R h
      simp only [moveB, Prod.mk.injEq] at hxy
      exact Prod.ext (mul_right_cancel (hxy.2 ▸ hxy.1)) hxy.2
    | twistC L R h h' =>
      have split : ∀ {F : Fin g → HandleFree g × HandleFree g} {x y},
          List.ofFn F = L ++ x :: y :: R →
          ∃ k k' : Fin g, (k : ℕ) = L.length ∧ (k' : ℕ) = L.length + 1 ∧ F k = x ∧ F k' = y ∧
            ∀ u v, L ++ u :: v :: R = List.ofFn (Function.update (Function.update F k u) k' v) := by
        intro F x y hF
        obtain ⟨k, hkn, hk, hset⟩ := exists_ofFn_update hF
        obtain ⟨k', hkn', hk', -⟩ := exists_ofFn_update (L := L ++ [x]) (h := y) (R := R)
          (by simpa using hF)
        have hkn'' : (k' : ℕ) = L.length + 1 := by simpa using hkn'
        refine ⟨k, k', hkn, hkn'', hk, hk', fun u v => ?_⟩
        obtain ⟨k'', hkn₂, -, hset'⟩ := exists_ofFn_update (L := L ++ [u]) (h := y) (R := R)
          (F := Function.update F k u) (by rw [← hset]; simp)
        obtain rfl : k'' = k' := Fin.ext (by rw [hkn₂, hkn']; simp)
        simpa using hset' v
      constructor
      · rintro ⟨φ, hφ, hF⟩
        obtain ⟨k, k', hkn, hkn', hk, hk', hset⟩ := split hF
        refine ⟨φ * chainTwist g (2 * (k : ℕ) + 1), mul_mem hφ (hC k (by omega)), ?_⟩
        rw [handleImages_mul_chainTwist_odd φ (k' := k') (by omega), hk, hk', hset]
      · rintro ⟨φ, hφ, hF⟩
        obtain ⟨k, k', hkn, hkn', hk, hk', hset⟩ := split hF
        refine ⟨φ * (chainTwist g (2 * (k : ℕ) + 1))⁻¹, mul_mem hφ (inv_mem (hC k (by omega))), ?_⟩
        have hne : k ≠ k' := fun e => by subst e; omega
        have hφ' := handleImages_mul_chainTwist_odd (φ * (chainTwist g (2 * (k : ℕ) + 1))⁻¹)
          (k := k) (k' := k') (by omega)
        rw [inv_mul_cancel_right] at hφ'
        set a := handleImages (φ * (chainTwist g (2 * (k : ℕ) + 1))⁻¹) k with ha
        set b := handleImages (φ * (chainTwist g (2 * (k : ℕ) + 1))⁻¹) k' with hb
        rw [hφ', Function.update_of_ne hne, Function.update_self] at hk
        rw [hφ', Function.update_self] at hk'
        have hu : bridgeLoop a b = bridgeLoop h h' := by
          rw [← bridgeLoop_move (bridgeLoop a b) a b rfl, hk, hk', bridgeLoop_move _ _ _ rfl]
        have hh : a = h := by
          rw [hu] at hk
          simp only [moveLeft, Prod.mk.injEq] at hk
          exact Prod.ext (mul_right_cancel hk.1) (mul_left_cancel hk.2)
        have hh' : b = h' := by
          rw [hu] at hk'
          simp only [moveRight, Prod.mk.injEq] at hk'
          exact Prod.ext (mul_left_cancel hk'.1) (mul_right_cancel hk'.2)
        rw [hset, ← hh, ← hh', hφ']
        congr 1
        funext i
        simp only [Function.update_apply, ha, hb]
        split_ifs with h₁ h₂ <;> simp [*]

/-- **The twists of handles and of neighbouring handles generate the stabiliser of the surface
word.** -/
theorem mem_of_twists_mem {K : Subgroup (wordStabilizer g)}
    (hA : ∀ k : Fin g, chainTwist g (2 * (k : ℕ)) ∈ K) (hB : ∀ k : Fin g, handleTwist g k ∈ K)
    (hC : ∀ k : ℕ, k + 1 < g → chainTwist g (2 * k + 1) ∈ K) (θ : wordStabilizer g) : θ ∈ K := by
  set hs : List ((Fin g ⊕ Fin g) × (Fin g ⊕ Fin g)) :=
    List.ofFn fun i => (Sum.inl i, Sum.inr i) with hhs
  have hmem : ∀ a, a ∈ blockNames hs := fun a => by
    rcases a with i | i <;> simp [blockNames, hhs]
  have hnd : (blockNames hs).Nodup := by
    rw [blockNames, hhs, List.nodup_flatMap]
    refine ⟨fun p hp => ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
      simp
    · rw [List.pairwise_ofFn]
      intro i j hij
      simp [Function.onFun, List.disjoint_left, hij.ne]
  have hword : mk (blocks hs) = surfaceRelator g := by
    rw [← wordValue_of, wordValue_blocks, hhs, List.map_ofFn, surfaceRelator]
    rfl
  have hfix : (θ : MulAut (HandleFree g)) (mk (blocks hs)) = mk (blocks hs) := by
    rw [hword]
    exact θ.2
  have hrel := related_of_fixes hnd hmem (θ : MulAut (HandleFree g)) hfix
  have hθimg : hs.map (fun p => ((θ : MulAut (HandleFree g)) (of p.1),
      (θ : MulAut (HandleFree g)) (of p.2))) =
      List.ofFn (handleImages θ) := by
    rw [hhs, List.map_ofFn]; rfl
  have hone : hs.map (fun p => (of p.1, of p.2)) =
      List.ofFn (handleImages (1 : wordStabilizer g)) := by
    rw [hhs, List.map_ofFn]; rfl
  rw [hθimg, hone] at hrel
  obtain ⟨φ, hφ, hF⟩ :=
    (exists_images_iff_of_related hA hB hC hrel).2 ⟨1, one_mem _, rfl⟩
  have heq : φ = θ := by
    have himg := List.ofFn_inj.1 hF
    refine Subtype.ext (mulAut_ext_letters fun z => ?_)
    have hpos : ∀ x, (φ : MulAut (HandleFree g)) (of x) =
        (θ : MulAut (HandleFree g)) (of x) := fun x => by
      rcases x with i | i
      exacts [congrArg Prod.fst (congrFun himg i), congrArg Prod.snd (congrFun himg i)]
    rcases z with ⟨x, b | b⟩
    · rw [show ((x, false) : (Fin g ⊕ Fin g) × Bool) = flipLetter (x, true) from rfl,
        letterVal_flipLetter, _root_.map_inv, _root_.map_inv]
      exact congrArg _ (hpos x)
    · exact hpos x
  exact heq ▸ hφ

end StableMappingClass.Generation
