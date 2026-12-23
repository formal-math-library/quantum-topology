import Canon.Other.Proofs.Lemmas.Manifold.CombinatorialFourManifold
import Canon.Other.Proofs.Lemmas.Manifold.CyclicComplex
import Canon.Other.Proofs.Manifold.Triangulation.Signature
import Mathlib.GroupTheory.Perm.Fin

/-!
# The cup form does not depend on the order of the vertices

Cochains are extended to all tuples of vertices by alternation. Exchanging two vertices that are
next to each other in an enumeration changes the value of the cup square of a cocycle on the
oriented 4-simplices by that of a coboundary, which vanishes on a cycle. So two orders of the
vertices of one oriented combinatorial 4-manifold give the same signature.
-/

noncomputable section

open Equiv QuadraticForm

namespace Canon

variable {V : Type*} [DecidableEq V]

namespace CupOrder

theorem eq_sign_mul_of_swap {W : Type*} {n : ℕ} {F : (Fin (n + 1) → W) → ℝ}
    (h : ∀ (g : Fin (n + 1) → W) (i : Fin n), F (g ∘ swap i.castSucc i.succ) = -F g)
    (g : Fin (n + 1) → W) (π : Perm (Fin (n + 1))) :
    F (g ∘ π) = ((Perm.sign π : ℤ) : ℝ) * F g := by
  have hπ : π ∈ Submonoid.closure (Set.range fun i : Fin n => swap i.castSucc i.succ) := by
    rw [Perm.mclosure_swap_castSucc_succ]; trivial
  induction hπ using Submonoid.closure_induction generalizing g with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [h, Perm.sign_swap (Fin.castSucc_lt_succ (i := i)).ne]
    simp
  | one => simp
  | mul x y _ _ hx hy =>
    rw [show g ∘ ⇑(x * y) = (g ∘ x) ∘ y from rfl, hy, hx, Perm.sign_mul]
    push_cast
    ring

section Extension

variable (K : OrderedSimplicialComplex V) {n : ℕ}

open Classical in
/-- A cochain on the increasing simplices, extended by zero to all tuples. -/
def extZero (z : K.Simplex n → ℝ) (g : Fin (n + 1) → V) : ℝ :=
  if h : (∀ i j : Fin (n + 1), i < j → K.rel (g i) (g j)) ∧ Finset.univ.image g ∈ K.faces then
    z ⟨g, h⟩
  else 0

/-- A cochain on the increasing simplices, extended to all tuples by alternation. -/
def altExt (z : K.Simplex n → ℝ) (g : Fin (n + 1) → V) : ℝ :=
  ∑ π : Perm (Fin (n + 1)), ((Perm.sign π : ℤ) : ℝ) * extZero K z (g ∘ π)

theorem altExt_comp (z : K.Simplex n → ℝ) (g : Fin (n + 1) → V) (σ : Perm (Fin (n + 1))) :
    altExt K z (g ∘ σ) = ((Perm.sign σ : ℤ) : ℝ) * altExt K z g := by
  rw [altExt, altExt, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun π => ?_
  simp only [Equiv.coe_mulLeft, Perm.sign_mul, show g ∘ ⇑(σ * π) = (g ∘ σ) ∘ π from rfl]
  rcases Int.units_eq_one_or (Perm.sign σ) with e | e <;> simp [e]

theorem altExt_simplex (z : K.Simplex n → ℝ) (s : K.Simplex n) : altExt K z s.1 = z s := by
  refine (Finset.sum_eq_single 1 (fun π _ hne => ?_) (by simp)).trans ?_
  · rw [extZero, dif_neg, mul_zero]
    intro h
    refine hne (Equiv.ext fun i => s.injective ?_)
    have hv : (⟨_, h⟩ : K.Simplex n) = s := OrderedSimplicialComplex.Simplex.eq_of_vertices_eq
      ((Finset.image_image (f := (⇑π)) (g := s.1)).symm.trans
        (by rw [Finset.image_univ_equiv]; rfl))
    exact congrFun (congrArg Subtype.val hv) i
  · simp only [Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Perm.coe_one,
      Function.comp_id, extZero]
    exact dif_pos s.2

theorem altExt_eq_zero (z : K.Simplex n → ℝ) (g : Fin (n + 1) → V)
    (h : ¬ (Function.Injective g ∧ Finset.univ.image g ∈ K.faces)) : altExt K z g = 0 := by
  refine Finset.sum_eq_zero fun π _ => ?_
  rw [extZero, dif_neg, mul_zero]
  intro hπ
  refine h ⟨?_, ?_⟩
  · have := OrderedSimplicialComplex.Simplex.injective (⟨_, hπ⟩ : K.Simplex n)
    exact ((π : Perm (Fin (n + 1))).injective_comp g).1 this
  · have := hπ.2
    rwa [← Finset.image_image, Finset.image_univ_equiv] at this

theorem altExt_add (z z' : K.Simplex n → ℝ) (g : Fin (n + 1) → V) :
    altExt K (z + z') g = altExt K z g + altExt K z' g := by
  simp only [altExt, ← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_congr rfl fun π _ => congrArg _ ?_
  unfold extZero
  split_ifs
  · rfl
  · exact (add_zero 0).symm

theorem altExt_smul (c : ℝ) (z : K.Simplex n → ℝ) (g : Fin (n + 1) → V) :
    altExt K (c • z) g = c * altExt K z g := by
  simp only [altExt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  unfold extZero
  split_ifs with h
  · exact mul_left_comm _ c (z ⟨g ∘ π, h⟩)
  · ring

theorem exists_simplex_comp {g : Fin (n + 1) → V} (hg : Function.Injective g)
    (hf : Finset.univ.image g ∈ K.faces) :
    ∃ (s : K.Simplex n) (π : Perm (Fin (n + 1))), g = s.1 ∘ π := by
  obtain ⟨s, hs⟩ := OrderedSimplicialComplex.exists_simplex (K := K) (n := n) hf
    (by rw [Finset.card_image_of_injective _ hg]; simp)
  have mem : ∀ i, ∃ j, s.1 j = g i := fun i => by
    have : g i ∈ s.vertices := hs ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 this
    exact ⟨j, hj⟩
  choose p hp using mem
  have hinj : Function.Injective p := fun a b e => hg (by rw [← hp a, ← hp b, e])
  exact ⟨s, Equiv.ofBijective p (Finite.injective_iff_bijective.1 hinj),
    funext fun i => (hp i).symm⟩

/-- Alternating functions supported on faces are the extensions of their values on simplices. -/
theorem eq_altExt {F : (Fin (n + 1) → V) → ℝ}
    (hF : ∀ g (π : Perm (Fin (n + 1))), F (g ∘ π) = ((Perm.sign π : ℤ) : ℝ) * F g)
    (h0 : ∀ g, ¬ (Function.Injective g ∧ Finset.univ.image g ∈ K.faces) → F g = 0) :
    altExt K (fun s => F s.1) = F := funext fun g => by
  by_cases h : Function.Injective g ∧ Finset.univ.image g ∈ K.faces
  · obtain ⟨s, π, rfl⟩ := exists_simplex_comp K h.1 h.2
    rw [altExt_comp, altExt_simplex, hF]
  · rw [altExt_eq_zero K _ g h, h0 g h]

end Extension

/-- The coboundary of a function of triples at a quadruple. -/
def delta (Z : (Fin 3 → V) → ℝ) (g : Fin 4 → V) : ℝ :=
  ∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) * Z (g ∘ i.succAbove)

omit [DecidableEq V] in
theorem delta_eq (Z : (Fin 3 → V) → ℝ) (g : Fin 4 → V) : delta Z g =
    Z ![g 1, g 2, g 3] - Z ![g 0, g 2, g 3] + Z ![g 0, g 1, g 3] - Z ![g 0, g 1, g 2] := by
  have e : ∀ i : Fin 4,
      g ∘ i.succAbove = ![g (i.succAbove 0), g (i.succAbove 1), g (i.succAbove 2)] :=
    fun i => funext fun x => by fin_cases x <;> rfl
  simp only [delta, Fin.sum_univ_four, e]
  simp [Fin.succAbove, Fin.lt_def]
  ring

omit [DecidableEq V] in
theorem swap_triple {Z : (Fin 3 → V) → ℝ}
    (hZ : ∀ g (π : Perm (Fin 3)), Z (g ∘ π) = ((Perm.sign π : ℤ) : ℝ) * Z g) (a b c : V) :
    Z ![b, a, c] = -Z ![a, b, c] ∧ Z ![a, c, b] = -Z ![a, b, c] := by
  constructor
  · have := hZ ![a, b, c] (swap 0 1)
    rw [show ![a, b, c] ∘ ⇑(swap (0 : Fin 3) 1) = ![b, a, c] from
      funext fun x => by fin_cases x <;> rfl] at this
    simpa using this
  · have := hZ ![a, b, c] (swap 1 2)
    rw [show ![a, b, c] ∘ ⇑(swap (1 : Fin 3) 2) = ![a, c, b] from
      funext fun x => by fin_cases x <;> rfl] at this
    simpa using this

omit [DecidableEq V] in
theorem delta_comp {Z : (Fin 3 → V) → ℝ}
    (hZ : ∀ g (π : Perm (Fin 3)), Z (g ∘ π) = ((Perm.sign π : ℤ) : ℝ) * Z g)
    (g : Fin 4 → V) (π : Perm (Fin 4)) :
    delta Z (g ∘ π) = ((Perm.sign π : ℤ) : ℝ) * delta Z g := by
  refine eq_sign_mul_of_swap (fun g i => ?_) g π
  have h := fun a b c => swap_triple hZ a b c
  fin_cases i <;> simp [delta_eq, swap_apply_def]
  · linarith [(h (g 0) (g 1) (g 3)).1, (h (g 0) (g 1) (g 2)).1]
  · linarith [(h (g 1) (g 2) (g 3)).1, (h (g 0) (g 1) (g 2)).2]
  · linarith [(h (g 1) (g 2) (g 3)).2, (h (g 0) (g 2) (g 3)).2]


section Ranking

variable {n : ℕ}

/-- The cup square of `Z` on the oriented 4-simplices `ε`, the vertices being ordered by `e`. -/
def rankedSum (e : Fin n ≃ V) (ε : (Fin 5 → V) → ℝ) (Z : (Fin 3 → V) → ℝ) : ℝ :=
  ∑ f : {f : Fin 5 → Fin n // StrictMono f}, ε (e ∘ f.1) *
    (Z ![e (f.1 0), e (f.1 1), e (f.1 2)] * Z ![e (f.1 2), e (f.1 3), e (f.1 4)])

variable {ε : (Fin 5 → V) → ℝ}
  (hε : ∀ g (π : Perm (Fin 5)), ε (g ∘ π) = ((Perm.sign π : ℤ) : ℝ) * ε g)
  (h0 : ∀ g, ¬ Function.Injective g → ε g = 0)

omit [DecidableEq V] in
include hε in
theorem eq_sign_mul_cons (g : Fin 5 → V) (j : Fin 5) :
    ε (Fin.cons (g j) (g ∘ j.succAbove) : Fin 5 → V) = (-1 : ℝ) ^ (j : ℕ) * ε g := by
  have e : (Fin.cons (g j) (g ∘ j.succAbove) : Fin 5 → V) = g ∘ ⇑j.cycleRange.symm := by
    funext x
    refine Fin.cases ?_ (fun y => ?_) x
    · simp [Fin.cycleRange_symm_zero]
    · simp [Fin.cycleRange_symm_succ]
  rw [e, hε, Perm.sign_symm, Fin.sign_cycleRange]
  push_cast
  ring

variable [Fintype V] (hc : ∀ g : Fin 4 → V, Function.Injective g → ∑ v, ε (Fin.cons v g) = 0)

omit [DecidableEq V] in
include hε h0 hc in
/-- The coboundary of any function of quadruples sums to zero over a cycle. -/
theorem sum_delta_eq_zero (e : Fin n ≃ V) (G : (Fin 4 → V) → ℝ) :
    ∑ f : {f : Fin 5 → Fin n // StrictMono f}, ε (e ∘ f.1) *
      ∑ j : Fin 5, (-1 : ℝ) ^ (j : ℕ) * G (e ∘ f.1 ∘ j.succAbove) = 0 := by
  let ι : {f : Fin 5 → Fin n // StrictMono f} × Fin 5 →
      {h : Fin 4 → Fin n // StrictMono h} × V := fun p =>
    (⟨p.1.1 ∘ p.2.succAbove, p.1.2.comp p.2.strictMono_succAbove⟩, e (p.1.1 p.2))
  have hr : ∀ p, Set.range p.1.1 = insert (e.symm (ι p).2) (Set.range (ι p).1.1) := fun p => by
    simp only [ι, Equiv.symm_apply_apply, Set.range_comp, Fin.range_succAbove]
    rw [← Set.image_insert_eq, Set.insert_eq, Set.union_compl_self, Set.image_univ]
  have hι : Function.Injective ι := fun p q h => by
    have hf : p.1 = q.1 := Subtype.ext ((p.1.2.range_inj q.1.2).1 (by rw [hr p, hr q, h]))
    refine Prod.ext hf (p.1.2.injective (e.injective ?_))
    have h2 : e (p.1.1 p.2) = e (q.1.1 q.2) := congrArg Prod.snd h
    rw [h2, hf]
  let T : {h : Fin 4 → Fin n // StrictMono h} × V → ℝ := fun q =>
    ε (Fin.cons q.2 (e ∘ q.1.1)) * G (e ∘ q.1.1)
  have hT : ∀ q ∉ Set.range ι, T q = 0 := by
    rintro ⟨h, v⟩ hq
    by_cases hv : e.symm v ∈ Set.range h.1
    · obtain ⟨i, hi⟩ := hv
      refine mul_eq_zero_of_left (h0 _ fun hinj => absurd
        (@hinj 0 i.succ (by simp [hi])) (Fin.succ_ne_zero i).symm) _
    · refine absurd ?_ hq
      let S : Finset (Fin n) := insert (e.symm v) (Finset.univ.image h.1)
      have hS : S.card = 5 := by
        rw [Finset.card_insert_of_notMem (by simpa using hv),
          Finset.card_image_of_injective _ h.2.injective]
        simp
      let f := S.orderEmbOfFin hS
      obtain ⟨j, hj⟩ : e.symm v ∈ Set.range f := by
        rw [Finset.range_orderEmbOfFin]; simp [S]
      refine ⟨(⟨f, f.strictMono⟩, j), Prod.ext (Subtype.ext
        (((f.strictMono.comp j.strictMono_succAbove).range_inj h.2).1 ?_)) (by simp [ι, hj])⟩
      change Set.range (⇑f ∘ j.succAbove) = Set.range h.1
      rw [Set.range_comp, Fin.range_succAbove, Set.image_compl_eq_range_sdiff_image f.injective,
        Finset.range_orderEmbOfFin, Set.image_singleton, hj]
      simp [S, Set.insert_sdiff_of_mem, hv]
  calc _ = ∑ p, T (ι p) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have := eq_sign_mul_cons hε (e ∘ f.1) j
        simp only [Function.comp_apply] at this
        simp only [T, ι, ← Function.comp_assoc, this]
        ring
    _ = ∑ q, T q := Fintype.sum_of_injective ι hι _ _ hT fun _ => rfl
    _ = 0 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun h _ => ?_
        simp only [T, ← Finset.sum_mul, hc _ (e.injective.comp h.2.injective), zero_mul]

variable {Z : (Fin 3 → V) → ℝ}
  (hZ : ∀ g (π : Perm (Fin 3)), Z (g ∘ π) = ((Perm.sign π : ℤ) : ℝ) * Z g)
  (hδ : ∀ g : Fin 5 → V, ε g ≠ 0 → ∀ j : Fin 5, delta Z (g ∘ j.succAbove) = 0)

include hε h0 hc hZ hδ in
/-- Exchanging two vertices next to each other does not change the cup square. -/
theorem rankedSum_swap {m : ℕ} (e : Fin (m + 1) ≃ V) (k : Fin m) :
    rankedSum ((swap k.castSucc k.succ).trans e) ε Z = rankedSum e ε Z := by
  classical
  set σ : Perm (Fin (m + 1)) := swap k.castSucc k.succ with hσ
  -- `σ` respects the order except between the two vertices exchanged
  have hlt : ∀ a b, a < b → ¬ (a = k.castSucc ∧ b = k.succ) → σ a < σ b := by
    intro a b hab hne
    simp only [hσ, swap_apply_def]
    simp only [Fin.ext_iff, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hab hne ⊢
    split_ifs <;> simp_all [Fin.val_castSucc, Fin.val_succ] <;> omega
  let both : (Fin 5 → Fin (m + 1)) → Prop := fun f =>
    k.castSucc ∈ Set.range f ∧ k.succ ∈ Set.range f
  have hboth : ∀ f : Fin 5 → Fin (m + 1), both (σ ∘ f) ↔ both f := fun f => by
    have : ∀ x, x ∈ Set.range (σ ∘ f) ↔ σ x ∈ Set.range f := fun x =>
      ⟨fun ⟨i, hi⟩ => ⟨i, by rw [← hi]; simp [hσ]⟩, fun ⟨i, hi⟩ => ⟨i, by simp [hi, hσ]⟩⟩
    simp only [both]
    rw [this, this, hσ, swap_apply_left, swap_apply_right, and_comm]
  have hmono : ∀ f : {f : Fin 5 → Fin (m + 1) // StrictMono f}, ¬ both f.1 →
      StrictMono (σ ∘ f.1) := fun f hb i j hij =>
    hlt _ _ (f.2 hij) fun h => hb ⟨⟨i, h.1⟩, ⟨j, h.2⟩⟩
  let φ : {f : Fin 5 → Fin (m + 1) // StrictMono f} → {f : Fin 5 → Fin (m + 1) // StrictMono f} :=
    fun f => if hb : both f.1 then f else ⟨σ ∘ f.1, hmono f hb⟩
  have hφ : Function.Involutive φ := fun f => by
    by_cases hb : both f.1
    · simp [φ, hb]
    · have h1 : φ f = ⟨σ ∘ f.1, hmono f hb⟩ := dif_neg hb
      rw [h1]
      simp only [φ]
      rw [dif_neg (fun h => hb ((hboth f.1).1 h))]
      exact Subtype.ext (funext fun i => by simp [hσ])
  let G : (Fin 4 → V) → ℝ := fun g =>
    if g 1 = e k.castSucc ∧ g 2 = e k.succ then
      Z ![g 0, g 1, g 2] * Z ![g 1, g 2, g 3] else 0
  have key : ∀ f : {f : Fin 5 → Fin (m + 1) // StrictMono f},
      ε (e ∘ f.1) * (Z ![e (f.1 0), e (f.1 1), e (f.1 2)] * Z ![e (f.1 2), e (f.1 3), e (f.1 4)]) -
        ε (σ.trans e ∘ (φ f).1) * (Z ![σ.trans e ((φ f).1 0), σ.trans e ((φ f).1 1),
          σ.trans e ((φ f).1 2)] * Z ![σ.trans e ((φ f).1 2), σ.trans e ((φ f).1 3),
            σ.trans e ((φ f).1 4)]) =
      ε (e ∘ f.1) * ∑ j : Fin 5, (-1 : ℝ) ^ (j : ℕ) * G (e ∘ f.1 ∘ j.succAbove) := by
    intro f
    by_cases hb : both f.1
    · obtain ⟨⟨a, ha⟩, ⟨b, hb'⟩⟩ := id hb
      have hab : a < b := f.2.lt_iff_lt.1 (by rw [ha, hb']; exact Fin.castSucc_lt_succ)
      obtain ⟨i, rfl, rfl⟩ : ∃ i : Fin 4, a = i.castSucc ∧ b = i.succ := by
        refine ⟨⟨a, by omega⟩, rfl, ?_⟩
        by_contra hne
        have hlt' : (⟨a, by omega⟩ : Fin 4).succ < b := by
          simp only [Fin.ext_iff, Fin.val_succ] at hne
          simp only [Fin.lt_def, Fin.val_succ] at hab ⊢
          omega
        have h1 : f.1 a < f.1 (⟨a, by omega⟩ : Fin 4).succ :=
          f.2 (by simp [Fin.lt_def])
        have h2 := f.2 hlt'
        rw [ha] at h1
        rw [hb'] at h2
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2
        omega
      set g : Fin 5 → V := e ∘ f.1 with hg
      have hg' : σ.trans e ∘ (φ f).1 = g ∘ swap i.castSucc i.succ := by
        simp only [φ, dif_pos hb]
        funext x
        simp only [hg, Function.comp_apply, Equiv.trans_apply]
        refine congrArg e ?_
        rcases eq_or_ne x i.castSucc with rfl | h1
        · simp [hσ, ha, hb']
        rcases eq_or_ne x i.succ with rfl | h2
        · simp [hσ, ha, hb']
        rw [swap_apply_of_ne_of_ne h1 h2, hσ, swap_apply_of_ne_of_ne
          (fun h => h1 (f.2.injective (h.trans ha.symm)))
          (fun h => h2 (f.2.injective (h.trans hb'.symm)))]
      have hgx : ∀ x, σ.trans e ((φ f).1 x) = g (swap i.castSucc i.succ x) := congrFun hg'
      rw [hg', hgx, hgx, hgx, hgx, hgx, hε, Perm.sign_swap Fin.castSucc_lt_succ.ne]
      by_cases hz : ε g = 0
      · simp [hz]
      have hinj : Function.Injective g := e.injective.comp f.2.injective
      have hd := hδ g hz
      have hs := fun a b c => swap_triple hZ a b c
      have hG : ∀ x : Fin 5, e (f.1 x) = g x := fun _ => rfl
      have hGj : ∀ j : Fin 5, G (e ∘ f.1 ∘ j.succAbove) =
          if j.succAbove 1 = i.castSucc ∧ j.succAbove 2 = i.succ then
            Z ![g (j.succAbove 0), g (j.succAbove 1), g (j.succAbove 2)] *
              Z ![g (j.succAbove 1), g (j.succAbove 2), g (j.succAbove 3)]
          else 0 := fun j => by
        simp only [G, Function.comp_apply, ← ha, ← hb', hG, hinj.eq_iff]
      have d0 : Z ![g 2, g 3, g 4] - Z ![g 1, g 3, g 4] + Z ![g 1, g 2, g 4] -
          Z ![g 1, g 2, g 3] = 0 := (delta_eq Z _).symm.trans (hd 0)
      have d4 : Z ![g 1, g 2, g 3] - Z ![g 0, g 2, g 3] + Z ![g 0, g 1, g 3] -
          Z ![g 0, g 1, g 2] = 0 := (delta_eq Z _).symm.trans (hd 4)
      simp only [hG, hGj, Fin.sum_univ_five]
      fin_cases i
      · simp [swap_apply_def, (hs (g 0) (g 1) (g 2)).1, Fin.succAbove]
      · simp [swap_apply_def, (hs (g 0) (g 1) (g 2)).2, Fin.succAbove]
        linear_combination ε g * Z ![g 0, g 1, g 2] * d0
      · simp [swap_apply_def, (hs (g 2) (g 3) (g 4)).1, Fin.succAbove]
        linear_combination -(ε g * Z ![g 2, g 3, g 4]) * d4
      · simp [swap_apply_def, (hs (g 2) (g 3) (g 4)).2, Fin.succAbove]
    · have h1 : φ f = ⟨σ ∘ f.1, hmono f hb⟩ := dif_neg hb
      have hσσ : ∀ x, σ.trans e ((φ f).1 x) = e (f.1 x) := fun x => by simp [h1, hσ]
      rw [show σ.trans e ∘ (φ f).1 = e ∘ f.1 from funext hσσ, hσσ, hσσ, hσσ, hσσ, hσσ, sub_self,
        Finset.sum_eq_zero fun j _ => ?_, mul_zero]
      exact mul_eq_zero_of_right _
        (if_neg fun h => hb ⟨⟨_, e.injective h.1⟩, ⟨_, e.injective h.2⟩⟩)
  have h := sum_delta_eq_zero hε h0 hc e G
  rw [← Finset.sum_congr rfl fun f _ => key f, Finset.sum_sub_distrib, sub_eq_zero] at h
  refine Eq.trans ?_ h.symm
  exact (Equiv.sum_comp hφ.toPerm _).symm

include hε h0 hc hZ hδ in
/-- The cup square is the same for all enumerations of the vertices. -/
theorem rankedSum_eq (e e' : Fin n ≃ V) : rankedSum e' ε Z = rankedSum e ε Z := by
  cases n with
  | zero => rw [Subsingleton.elim e' e]
  | succ m =>
    suffices h : ∀ (π : Perm (Fin (m + 1))) (e : Fin (m + 1) ≃ V),
        rankedSum (π.trans e) ε Z = rankedSum e ε Z by
      have := h (e'.trans e.symm) e
      rwa [Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.trans_refl] at this
    intro π
    have hπ : π ∈ Submonoid.closure (Set.range fun i : Fin m => swap i.castSucc i.succ) := by
      rw [Perm.mclosure_swap_castSucc_succ]; trivial
    induction hπ using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact fun e => rankedSum_swap hε h0 hc hZ hδ e i
    | one => intro e; rfl
    | mul x y _ _ hx hy =>
      intro e
      rw [show (x * y).trans e = y.trans (x.trans e) from rfl, hy, hx]

end Ranking

end CupOrder

namespace OrientedCombinatorialFourManifold

open CupOrder OrderedSimplicialComplex

variable [Fintype V] (M : OrientedCombinatorialFourManifold V)

/-- The signed 4-simplices form a cycle. -/
theorem sum_sign_mul_coboundary (w : M.Simplex 3 → ℝ) :
    ∑ t, ((M.sign t : ℤ) : ℝ) * M.simplicialCoboundary ℝ 3 w t = 0 := by
  classical
  let c : M.Simplex 4 × Fin 5 → ℤˣ := fun p => M.sign p.1 * (-1) ^ (p.2 : ℕ)
  have h : ∑ p : M.Simplex 4 × Fin 5, ((c p : ℤ) : ℝ) * w (p.1.face p.2) = 0 := by
    rw [← Finset.sum_fiberwise Finset.univ (fun p : M.Simplex 4 × Fin 5 => p.1.face p.2)]
    refine Finset.sum_eq_zero fun τ _ => ?_
    obtain ⟨p, ⟨hp, hp1⟩, hpu⟩ := M.existsUnique_coface τ 1
    obtain ⟨q, ⟨hq, hq1⟩, hqu⟩ := M.existsUnique_coface τ (-1)
    have hpq : p ≠ q := fun e => by
      rw [e, hq1] at hp1; exact absurd hp1 (by decide)
    rw [show (Finset.univ.filter fun r : M.Simplex 4 × Fin 5 => r.1.face r.2 = τ) = {p, q} from ?_,
      Finset.sum_pair hpq, hp, hq, show c p = 1 from hp1, show c q = -1 from hq1]
    · simp
    · ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun hr => ?_, by rintro (rfl | rfl) <;> assumption⟩
      exact (Int.units_eq_one_or (c r)).imp (fun e => hpu r ⟨hr, e⟩) fun e => hqu r ⟨hr, e⟩
  rw [Fintype.sum_prod_type] at h
  refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) h
  change _ * (∑ i : Fin 5, (-1 : ℝ) ^ (i : ℕ) * w (t.face i)) = _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [c]
  push_cast
  ring

/-- The signs of the 4-simplices as a function of their vertices in any order. -/
def orientationFunction : (Fin 5 → V) → ℝ :=
  altExt M.toOrderedSimplicialComplex fun t => ((M.sign t : ℤ) : ℝ)

theorem orientationFunction_eq_zero (g : Fin 5 → V)
    (h : ¬ (Function.Injective g ∧ Finset.univ.image g ∈ M.faces)) :
    M.orientationFunction g = 0 :=
  altExt_eq_zero _ _ g h

theorem sum_orientationFunction_cons (g : Fin 4 → V) (hg : Function.Injective g) :
    ∑ v, M.orientationFunction (Fin.cons v g) = 0 := by
  classical
  by_cases hf : Finset.univ.image g ∈ M.faces
  swap
  · refine Finset.sum_eq_zero fun v _ => M.orientationFunction_eq_zero _ fun h => hf ?_
    exact (M.isRelLowerSet_faces h.2).2 (fun x hx => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_image.2 ⟨i.succ, Finset.mem_univ _, Fin.cons_succ ..⟩)
      (Finset.univ_nonempty.image _)
  obtain ⟨τ, π, rfl⟩ := exists_simplex_comp M.toOrderedSimplicialComplex hg hf
  let π' : Perm (Fin 5) := Perm.decomposeFin.symm (0, π)
  have hπ : ∀ v, (Fin.cons v (τ.1 ∘ π) : Fin 5 → V) = (Fin.cons v τ.1 : Fin 5 → V) ∘ π' := fun v =>
    funext fun x => by
      refine Fin.cases ?_ (fun y => ?_) x
      · simp [π']
      · simp [π']
  suffices h : ∑ v, M.orientationFunction (Fin.cons v τ.1) = 0 by
    simp only [hπ, orientationFunction, altExt_comp, ← Finset.mul_sum]
    exact mul_eq_zero_of_right _ h
  obtain ⟨p, ⟨hp, hp1⟩, hpu⟩ := M.existsUnique_coface τ 1
  obtain ⟨q, ⟨hq, hq1⟩, hqu⟩ := M.existsUnique_coface τ (-1)
  -- the two vertices completing the tetrahedron to a 4-simplex, with the signs induced there
  have val : ∀ (r : M.Simplex 4 × Fin 5) (ε : ℤˣ), r.1.face r.2 = τ →
      M.sign r.1 * (-1) ^ (r.2 : ℕ) = ε →
      M.orientationFunction (Fin.cons (r.1.1 r.2) τ.1) = ((ε : ℤ) : ℝ) := by
    rintro ⟨t, i⟩ ε ht hs
    subst ht hs
    refine (eq_sign_mul_cons (altExt_comp _ _) t.1 i).trans ?_
    rw [altExt_simplex]
    push_cast
    ring
  have vtx : ∀ r : M.Simplex 4 × Fin 5, r.1.face r.2 = τ →
      r.1.vertices = insert (r.1.1 r.2) τ.vertices := fun r hr => by
    have hm : r.1.1 r.2 ∈ r.1.vertices := Finset.mem_image_of_mem _ (Finset.mem_univ r.2)
    have h1 : τ.vertices = r.1.vertices.erase (r.1.1 r.2) :=
      (congrArg Simplex.vertices hr.symm).trans (Simplex.vertices_face r.1 r.2)
    exact (Finset.insert_erase hm).symm.trans (congrArg (insert (r.1.1 r.2)) h1.symm)
  have hpq : p.1.1 p.2 ≠ q.1.1 q.2 := fun e => by
    obtain ⟨t, i⟩ := p
    obtain ⟨u, j⟩ := q
    obtain rfl : t = u := Simplex.eq_of_vertices_eq (by rw [vtx _ hp, vtx _ hq, e])
    obtain rfl : i = j := t.injective e
    exact absurd (hp1.symm.trans hq1) (by decide)
  rw [Fintype.sum_eq_add (p.1.1 p.2) (q.1.1 q.2) hpq, val p 1 hp hp1, val q (-1) hq hq1]
  · simp
  rintro v ⟨hvp, hvq⟩
  by_contra hne
  obtain ⟨hinj, himg⟩ : Function.Injective (Fin.cons v τ.1 : Fin 5 → V) ∧
      Finset.univ.image (Fin.cons v τ.1 : Fin 5 → V) ∈ M.faces := by
    by_contra h
    exact hne (M.orientationFunction_eq_zero _ h)
  obtain ⟨t, ρ, ht⟩ := exists_simplex_comp M.toOrderedSimplicialComplex hinj himg
  have hv : t.1 (ρ 0) = v := (congrFun ht 0).symm
  have hface : t.face (ρ 0) = τ := Simplex.eq_of_vertices_eq (by
    rw [Simplex.vertices_face, hv]
    have : t.vertices = insert v τ.vertices := by
      have h1 : t.vertices = Finset.univ.image (Fin.cons v τ.1 : Fin 5 → V) := by
        rw [ht, ← Finset.image_image, Finset.image_univ_equiv]; rfl
      rw [h1]
      ext x
      simp [Simplex.vertices, Fin.exists_fin_succ, eq_comm]
    rw [this, Finset.erase_insert fun hm => ?_]
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hm
    let c : Fin 5 → V := Fin.cons v τ.1
    have hc : c i.succ = c 0 := by simpa [c] using hi
    exact Fin.succ_ne_zero (n := 4) i (hinj hc))
  rcases Int.units_eq_one_or (M.sign t * (-1) ^ (ρ 0 : ℕ)) with h | h
  · exact hvp (by rw [← hpu (t, ρ 0) ⟨hface, h⟩]; exact hv.symm)
  · exact hvq (by rw [← hqu (t, ρ 0) ⟨hface, h⟩]; exact hv.symm)

/-- A 2-cochain as an alternating function of triples. -/
def alternated (z : M.Simplex 2 → ℝ) : (Fin 3 → V) → ℝ :=
  altExt M.toOrderedSimplicialComplex z

theorem delta_alternated_eq_zero {z : M.Simplex 2 → ℝ}
    (hz : M.simplicialCoboundary ℝ 2 z = 0) (g : Fin 4 → V) (hg : Function.Injective g)
    (hf : Finset.univ.image g ∈ M.faces) : delta (M.alternated z) g = 0 := by
  obtain ⟨s, π, rfl⟩ := exists_simplex_comp M.toOrderedSimplicialComplex hg hf
  refine (delta_comp (Z := M.alternated z) (altExt_comp _ _) s.1 π).trans ?_
  refine mul_eq_zero_of_right _ ?_
  refine Eq.trans ?_ (congrFun hz s)
  change (∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) * M.alternated z (s.1 ∘ i.succAbove)) =
    ∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) * z (s.face i)
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg ((-1 : ℝ) ^ (i : ℕ) * ·) (altExt_simplex _ _ (s.face i))

theorem delta_alternated_face_eq_zero {z : M.Simplex 2 → ℝ}
    (hz : M.simplicialCoboundary ℝ 2 z = 0) (g : Fin 5 → V) (hg : M.orientationFunction g ≠ 0)
    (j : Fin 5) : delta (M.alternated z) (g ∘ j.succAbove) = 0 := by
  obtain ⟨hinj, himg⟩ : Function.Injective g ∧ Finset.univ.image g ∈ M.faces := by
    by_contra h
    exact hg (M.orientationFunction_eq_zero g h)
  refine M.delta_alternated_eq_zero hz _ (hinj.comp Fin.succAbove_right_injective)
    ((M.isRelLowerSet_faces himg).2 (fun x hx => ?_) (Finset.univ_nonempty.image _))
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem exists_enumeration :
    ∃ e : Fin (Fintype.card V) ≃ V, ∀ a b, a < b ↔ M.order.lt (e a) (e b) := by
  let := M.order
  exact ⟨(monoEquivOfFin V rfl).toEquiv, fun a b => (monoEquivOfFin V rfl).lt_iff_lt.symm⟩

theorem cupPairing_eq_rankedSum (z : M.Simplex 2 → ℝ) :
    ∃ e : Fin (Fintype.card V) ≃ V, M.cupPairing M.sign z z =
      rankedSum e M.orientationFunction (M.alternated z) := by
  classical
  obtain ⟨e, he⟩ := M.exists_enumeration
  refine ⟨e, ?_⟩
  let ι : M.Simplex 4 → {f : Fin 5 → Fin (Fintype.card V) // StrictMono f} := fun t =>
    ⟨fun x => e.symm (t.1 x), fun i j h => (he _ _).2 (by
      simpa only [Equiv.apply_symm_apply] using ((M.rel_iff _ _).1 (t.2.1 i j h)).1)⟩
  have hι : ∀ t, e ∘ (ι t).1 = t.1 := fun t => funext fun x => e.apply_symm_apply _
  refine Fintype.sum_of_injective ι (fun t u h => ?_) _ _ (fun f hf => ?_) fun t => ?_
  · exact Subtype.ext ((hι t).symm.trans ((congrArg (fun f => e ∘ f.1) h).trans (hι u)))
  · refine mul_eq_zero_of_left (M.orientationFunction_eq_zero _ fun h => hf ?_) _
    refine ⟨⟨e ∘ f.1, fun i j hij => (M.rel_iff _ _).2 ⟨(he _ _).1 (f.2 hij), ?_⟩, h.2⟩,
      Subtype.ext (funext fun x => e.symm_apply_apply _)⟩
    exact (M.isRelLowerSet_faces h.2).2 (by simp [Finset.insert_subset_iff])
      (Finset.insert_nonempty _ _)
  · have tri : ∀ a b c h, z (t.triangle a b c h) = M.alternated z ![t.1 a, t.1 b, t.1 c] :=
      fun a b c h => (altExt_simplex _ z (t.triangle a b c h)).symm
    have hx : ∀ x, e ((ι t).1 x) = t.1 x := congrFun (hι t)
    rw [hι, hx, hx, hx, hx, hx, ← tri 0 1 2 (by decide), ← tri 2 3 4 (by decide),
      orientationFunction, altExt_simplex]

/-- Two 4-simplices on a tetrahedron induce opposite signs on it, in any order of the vertices. -/
theorem orientationFunction_cons_add_eq_zero (g : Fin 4 → V) (hg : Function.Injective g) {v w : V}
    (hvw : v ≠ w)
    (hv : M.orientationFunction (Fin.cons v g) ≠ 0)
    (hw : M.orientationFunction (Fin.cons w g) ≠ 0) :
    M.orientationFunction (Fin.cons v g) + M.orientationFunction (Fin.cons w g) = 0 := by
  refine (Fintype.sum_eq_add (f := fun x => M.orientationFunction (Fin.cons x g)) v w hvw
    fun u ⟨huv, huw⟩ => ?_).symm.trans (M.sum_orientationFunction_cons g hg)
  by_contra hu
  have supp : ∀ x, M.orientationFunction (Fin.cons x g) ≠ 0 →
      x ∉ Finset.univ.image g ∧ insert x (Finset.univ.image g) ∈ M.faces := fun x hx => by
    obtain ⟨hinj, himg⟩ : Function.Injective (Fin.cons x g : Fin 5 → V) ∧
        Finset.univ.image (Fin.cons x g : Fin 5 → V) ∈ M.faces := by
      by_contra h
      exact hx (M.orientationFunction_eq_zero _ h)
    refine ⟨fun hm => ?_, ?_⟩
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hm
      let c : Fin 5 → V := Fin.cons x g
      have hc : c i.succ = c 0 := by simpa [c] using hi
      exact Fin.succ_ne_zero (n := 4) i (hinj hc)
    · convert himg using 1
      ext y
      simp [Fin.exists_fin_succ, eq_comm]
  obtain ⟨τ, π, rfl⟩ := exists_simplex_comp M.toOrderedSimplicialComplex hg
    ((M.isRelLowerSet_faces (supp v hv).2).2 (Finset.subset_insert _ _)
      (Finset.univ_nonempty.image _))
  have hτ : Finset.univ.image (τ.1 ∘ π) = τ.vertices := by
    rw [← Finset.image_image, Finset.image_univ_equiv]; rfl
  simp only [hτ] at supp
  -- each of the three vertices gives a coface of `τ`, and there are only two
  have coface : ∀ x, M.orientationFunction (Fin.cons x (τ.1 ∘ π)) ≠ 0 →
      ∃ r : M.Simplex 4 × Fin 5, r.1.face r.2 = τ ∧ r.1.1 r.2 = x := fun x hx => by
    obtain ⟨hx1, hx2⟩ := supp x hx
    obtain ⟨t, ht⟩ := exists_simplex (K := M.toOrderedSimplicialComplex) (n := 4) hx2
      (by rw [Finset.card_insert_of_notMem hx1, τ.card_vertices])
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1
      (show x ∈ t.vertices from ht ▸ Finset.mem_insert_self x _)
    exact ⟨(t, i), Simplex.eq_of_vertices_eq
      (by rw [Simplex.vertices_face, hi, ht, Finset.erase_insert hx1]), hi⟩
  obtain ⟨p, ⟨hp, hp1⟩, hpu⟩ := M.existsUnique_coface τ 1
  obtain ⟨q, ⟨hq, hq1⟩, hqu⟩ := M.existsUnique_coface τ (-1)
  obtain ⟨a, ha, rfl⟩ := coface v hv
  obtain ⟨b, hb, rfl⟩ := coface w hw
  obtain ⟨c, hc, rfl⟩ := coface u hu
  have key : ∀ r : M.Simplex 4 × Fin 5, r.1.face r.2 = τ → r = p ∨ r = q := fun r hr =>
    (Int.units_eq_one_or _).imp (fun h => hpu r ⟨hr, h⟩) fun h => hqu r ⟨hr, h⟩
  rcases key a ha with rfl | rfl <;> rcases key b hb with rfl | rfl <;>
    rcases key c hc with rfl | rfl <;> contradiction

/-- An oriented combinatorial 4-manifold can be given any order of its vertices, with the same
orientation. -/
theorem exists_reordered (o : LinearOrder V) :
    ∃ M' : OrientedCombinatorialFourManifold V, M'.order = o ∧
      M'.toAbstractSimplicialComplex = M.toAbstractSimplicialComplex ∧
      ∀ (t : M.Simplex 4) (t' : M'.Simplex 4) (π : Perm (Fin 5)), t'.1 = t.1 ∘ π →
        M'.sign t' = M.sign t * Perm.sign π := by
  classical
  let K : OrderedSimplicialComplex V :=
    { toAbstractSimplicialComplex := M.toAbstractSimplicialComplex
      rel := fun v w => o.lt v w ∧ {v, w} ∈ M.faces
      mem_of_rel := And.right
      rel_irrefl := fun v h => (@lt_irrefl V o.toPreorder v) h.1
      rel_trans := fun {s} hs u hu v _ w hw h h' => ⟨@lt_trans V o.toPreorder _ _ _ h.1 h'.1,
        (M.isRelLowerSet_faces hs).2 (by simp [Finset.insert_subset_iff, hu, hw])
          (Finset.insert_nonempty _ _)⟩
      rel_or_rel := fun {s} hs v hv w hw hne =>
        (@lt_or_gt_of_ne V o v w hne).imp
          (fun h => ⟨h, (M.isRelLowerSet_faces hs).2 (by simp [Finset.insert_subset_iff, hv, hw])
            (Finset.insert_nonempty _ _)⟩)
          (fun h => ⟨h, (M.isRelLowerSet_faces hs).2 (by simp [Finset.insert_subset_iff, hv, hw])
            (Finset.insert_nonempty _ _)⟩) }
  have ex : ∀ t' : K.Simplex 4, ∃ (t : M.Simplex 4) (π : Perm (Fin 5)), t'.1 = t.1 ∘ π :=
    fun t' => exists_simplex_comp M.toOrderedSimplicialComplex t'.injective t'.2.2
  choose T P hTP using ex
  have hval : ∀ t' : K.Simplex 4, M.orientationFunction t'.1 =
      (((M.sign (T t') * Perm.sign (P t') : ℤˣ) : ℤ) : ℝ) := fun t' => by
    conv_lhs => rw [hTP t']
    rw [orientationFunction, altExt_comp, altExt_simplex]
    push_cast
    ring
  have hne : ∀ z : ℤˣ, ((z : ℤ) : ℝ) ≠ 0 := fun z => by simp
  have cast_inj : ∀ z z' : ℤˣ, ((z : ℤ) : ℝ) = ((z' : ℤ) : ℝ) → z = z' := fun z z' h =>
    Units.ext (by exact_mod_cast h)
  refine ⟨{ toOrderedSimplicialComplex := K
            order := o
            rel_iff := fun _ _ => Iff.rfl
            isCombinatorialFourManifold := M.isCombinatorialFourManifold
            sign := fun t' => M.sign (T t') * Perm.sign (P t')
            sign_coherent := ?_ }, rfl, rfl, fun t t' π ht => ?_⟩
  · intro t t' i j hne' hface
    have hv : t.1 i ≠ t'.1 j := fun e => hne' (Simplex.eq_of_vertices_eq (by
      have h := congrArg Simplex.vertices hface
      rw [Simplex.vertices_face, Simplex.vertices_face, e] at h
      have hm : t.1 i ∈ t.vertices := Finset.mem_image_of_mem _ (Finset.mem_univ i)
      have hm' : t'.1 j ∈ t'.vertices := Finset.mem_image_of_mem _ (Finset.mem_univ j)
      exact (Finset.insert_erase (e ▸ hm)).symm.trans
        ((congrArg (insert (t'.1 j)) h).trans (Finset.insert_erase hm'))))
    have hg : t.1 ∘ i.succAbove = t'.1 ∘ j.succAbove := congrArg Subtype.val hface
    have e1 := eq_sign_mul_cons (ε := M.orientationFunction) (altExt_comp _ _) t.1 i
    have e2 := eq_sign_mul_cons (ε := M.orientationFunction) (altExt_comp _ _) t'.1 j
    rw [hval] at e1 e2
    rw [← hg] at e2
    have h := M.orientationFunction_cons_add_eq_zero (t.1 ∘ i.succAbove)
      (t.injective.comp Fin.succAbove_right_injective) hv
      (by rw [e1]; exact mul_ne_zero (by simp) (hne _))
      (by rw [e2]; exact mul_ne_zero (by simp) (hne _))
    rw [e1, e2] at h
    refine cast_inj _ _ ?_
    push_cast at h ⊢
    linarith
  · refine cast_inj _ _ ?_
    have h2 := hval t'
    rw [ht, orientationFunction, altExt_comp, altExt_simplex] at h2
    push_cast at h2 ⊢
    linarith

/-- The signature depends only on the complex and on its orientation, not on the order of the
vertices. -/
theorem signature_eq_of_sign_eq (M M' : OrientedCombinatorialFourManifold V)
    (hK : M'.toAbstractSimplicialComplex = M.toAbstractSimplicialComplex)
    (hs : ∀ (t : M.Simplex 4) (t' : M'.Simplex 4) (π : Perm (Fin 5)), t'.1 = t.1 ∘ π →
      M'.sign t' = M.sign t * Perm.sign π) :
    M'.signature = M.signature := by
  classical
  have hf : M'.faces = M.faces := congrArg (fun K : AbstractSimplicialComplex V => K.faces) hK
  have hε : M'.orientationFunction = M.orientationFunction := by
    have h : ∀ t' : M'.Simplex 4,
        M.orientationFunction t'.1 = ((M'.sign t' : ℤ) : ℝ) := fun t' => by
      obtain ⟨t, π, ht⟩ := exists_simplex_comp M.toOrderedSimplicialComplex t'.injective
        (hf ▸ t'.2.2 : Finset.univ.image t'.1 ∈ M.faces)
      rw [hs t t' π ht, ht, orientationFunction, altExt_comp, altExt_simplex]
      push_cast
      ring
    rw [← eq_altExt M'.toOrderedSimplicialComplex (F := M.orientationFunction) (altExt_comp _ _)
      fun g hg => M.orientationFunction_eq_zero g fun h => hg ⟨h.1, hf ▸ h.2⟩]
    exact congrArg (altExt _) (funext fun t' => (h t').symm)
  have hZ : ∀ z, M'.alternated (fun s => M.alternated z s.1) = M.alternated z := fun z =>
    eq_altExt _ (altExt_comp _ _) fun g hg => altExt_eq_zero _ z g fun h => hg ⟨h.1, hf ▸ h.2⟩
  let L : LinearMap.ker (M.simplicialCoboundary ℝ 2) →ₗ[ℝ]
      LinearMap.ker (M'.simplicialCoboundary ℝ 2) :=
    { toFun := fun z => ⟨fun s => M.alternated z.1 s.1, by
        rw [LinearMap.mem_ker]
        funext s
        exact M.delta_alternated_eq_zero z.2 s.1 s.injective (hf ▸ s.2.2)⟩
      map_add' := fun z z' => Subtype.ext (funext fun s => altExt_add _ z.1 z'.1 s.1)
      map_smul' := fun c z => Subtype.ext (funext fun s => altExt_smul _ c z.1 s.1) }
  have hL : Function.Surjective L := fun w => by
    refine ⟨⟨fun s => M'.alternated w.1 s.1, ?_⟩, Subtype.ext (funext fun s' => ?_)⟩
    · rw [LinearMap.mem_ker]
      funext s
      exact M'.delta_alternated_eq_zero w.2 s.1 s.injective (hf.symm ▸ s.2.2)
    · change M.alternated (fun s => M'.alternated w.1 s.1) s'.1 = w.1 s'
      rw [alternated, eq_altExt M.toOrderedSimplicialComplex (F := M'.alternated w.1)
        (altExt_comp _ _) fun g hg => altExt_eq_zero _ w.1 g fun h => hg ⟨h.1, hf ▸ h.2⟩]
      exact altExt_simplex _ _ s'
  have hform : M.cupForm M.sign = (M'.cupForm M'.sign).comp L := QuadraticMap.ext fun z => by
    change M.cupPairing M.sign z.1 z.1 = M'.cupPairing M'.sign (L z).1 (L z).1
    obtain ⟨e, he⟩ := M.cupPairing_eq_rankedSum z.1
    obtain ⟨e', he'⟩ := M'.cupPairing_eq_rankedSum (L z).1
    rw [he, he', hε, show M'.alternated (L z).1 = M.alternated z.1 from hZ z.1]
    exact (rankedSum_eq (altExt_comp _ _)
      (fun g hg => M.orientationFunction_eq_zero g fun h => hg h.1)
      M.sum_orientationFunction_cons (altExt_comp _ _)
      (M.delta_alternated_face_eq_zero z.2) e e').symm
  have hneg : -(M'.cupForm M'.sign).comp L = (-(M'.cupForm M'.sign)).comp L :=
    QuadraticMap.ext fun _ => rfl
  rw [signature, signature, OrderedSimplicialComplex.cupSignature,
    OrderedSimplicialComplex.cupSignature, hform, sigNeg, sigNeg, hneg,
    Test.Signature.sigPos_comp_surjective _ _ hL, Test.Signature.sigPos_comp_surjective _ _ hL]

end OrientedCombinatorialFourManifold

end Canon
