/-
The left-right reflection of Temperley–Lieb diagrams, and the transfer of statements about
strands added on the right to strands added on the left.
-/
import Canon.Lemmas.TemperleyLieb.MarkovTrace
import Canon.Lemmas.TemperleyLieb.MirrorPlanar
import Canon.Lemmas.TemperleyLieb.TensorLaws
import Canon.TemperleyLieb.TensorIdeal

/-!
# The left-right reflection

Reversing both rows of a strip sends crossingless pairings to crossingless pairings
(`IsDiagram.mirrorCast`), commutes with stacking and keeps the closed loops (`stack_mirrorCast`),
keeps the loops of the closure (`closureLoops_mirrorCast`) and exchanges the two factors of a
juxtaposition (`mirrorCast_tensorPartner`). The reflection is stated with the numbers of points
of the target strip given as equal numbers, so that the exchange of the factors needs no cast.

On combinations of diagrams, `mirrorLin` commutes with composition, preserves the Markov trace
and exchanges the factors of `tensorLin`. Consequently the negligible morphisms are closed under
adding strands on the left as soon as they are closed under adding strands on the right
(`isNegligible_tensorHom_id_left`).
-/

namespace TemperleyLiebB

open Sum

section raw

variable {l l' m m' n n' p p' : ℕ}

/-- The left-right reflection of the boundary points of a strip, read on a strip whose numbers
of points are given as equal numbers: both rows are reversed. -/
def mirrorEquiv (hm : m = m') (hn : n = n') : Fin m ⊕ Fin n ≃ Fin m' ⊕ Fin n' :=
  Equiv.sumCongr (Fin.revPerm.trans (finCongr hm)) (Fin.revPerm.trans (finCongr hn))

/-- The reflection of a bottom point. -/
theorem mirrorEquiv_inl (hm : m = m') (hn : n = n') (i : Fin m) :
    mirrorEquiv hm hn (inl i) = inl (Fin.cast hm i.rev) := rfl

/-- The reflection of a top point. -/
theorem mirrorEquiv_inr (hm : m = m') (hn : n = n') (j : Fin n) :
    mirrorEquiv hm hn (inr j) = inr (Fin.cast hn j.rev) := rfl

/-- Reflecting twice gives the point back. -/
theorem mirrorEquiv_symm (hm : m = m') (hn : n = n') :
    (mirrorEquiv hm hn).symm = mirrorEquiv hm.symm hn.symm := by
  subst hm hn
  ext x
  rw [Equiv.symm_apply_eq]
  rcases x with i | j
  · rw [mirrorEquiv_inl, mirrorEquiv_inl]; simp
  · rw [mirrorEquiv_inr, mirrorEquiv_inr]; simp

/-- The pairing of the left-right reflection of a strip. -/
def mirrorCast (hm : m = m') (hn : n = n') (f : Fin m ⊕ Fin n → Fin m ⊕ Fin n) :
    Fin m' ⊕ Fin n' → Fin m' ⊕ Fin n' :=
  fun x => mirrorEquiv hm hn (f ((mirrorEquiv hm hn).symm x))

/-- The reflected pairing acts on reflected points as the pairing acts on the points. -/
theorem mirrorCast_apply (hm : m = m') (hn : n = n') (f : Fin m ⊕ Fin n → Fin m ⊕ Fin n)
    (x : Fin m ⊕ Fin n) : mirrorCast hm hn f (mirrorEquiv hm hn x) = mirrorEquiv hm hn (f x) := by
  simp [mirrorCast]

/-- Reflecting a pairing twice gives it back. -/
theorem mirrorCast_mirrorCast (hm : m = m') (hn : n = n') (f : Fin m ⊕ Fin n → Fin m ⊕ Fin n) :
    mirrorCast hm.symm hn.symm (mirrorCast hm hn f) = f := by
  funext x
  simp [mirrorCast, mirrorEquiv_symm]
  rw [← mirrorEquiv_symm hm hn]
  simp

/-- The left-right reflection of a crossingless pairing is crossingless. -/
theorem IsDiagram.mirrorCast (hm : m = m') (hn : n = n') {f : Fin m ⊕ Fin n → Fin m ⊕ Fin n}
    (hf : IsDiagram f) : IsDiagram (mirrorCast hm hn f) := by
  subst hm hn
  exact hf.mirror

/-- The reflection of a pairing without fixed points is a pairing without fixed points. -/
theorem isPairing_mirrorCast (hm : m = m') (hn : n = n') {f : Fin m ⊕ Fin n → Fin m ⊕ Fin n}
    (hf : IsPairing f ∅) : IsPairing (mirrorCast hm hn f) ∅ := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · simp [mirrorCast, hf.1 _]
  · simp only [mirrorCast, Set.mem_empty_iff_false, iff_false]
    intro e
    have h := (hf.2 ((mirrorEquiv hm hn).symm x)).1
      ((mirrorEquiv hm hn).injective (by simpa using e))
    exact Set.notMem_empty _ h

/-- The colouring matrix of a reflected pairing: the colourings are reversed. -/
theorem colMatrix_mirrorCast (C : Type*) (f : Fin m ⊕ Fin n → Fin m ⊕ Fin n) (X : Fin m → C)
    (Y : Fin n → C) :
    colMatrix C (mirrorCast rfl rfl f) X Y =
      colMatrix C f (fun i => X i.rev) (fun j => Y j.rev) := by
  classical
  have key : ∀ x, Sum.elim (fun i => X i.rev) (fun j => Y j.rev) x =
      Sum.elim X Y (mirrorEquiv rfl rfl x) := by
    rintro (i | j) <;> rfl
  have hc : Compat (mirrorCast rfl rfl f) (Sum.elim X Y) ↔
      Compat f (Sum.elim (fun i => X i.rev) (fun j => Y j.rev)) := by
    unfold Compat
    constructor
    · intro h x
      rw [key, key, ← mirrorCast_apply]
      exact h _
    · intro h x
      obtain ⟨x, rfl⟩ := (mirrorEquiv (rfl : m = m) (rfl : n = n)).surjective x
      rw [mirrorCast_apply, ← key, ← key]
      exact h x
  unfold colMatrix wt
  simp only [hc]

/-- A sum over colourings is not changed by reversing the colourings. -/
theorem sum_comp_rev {C : Type*} [Fintype C] {M : Type*} [AddCommMonoid M] (F : (Fin m → C) → M) :
    ∑ Y : Fin m → C, F (fun j => Y j.rev) = ∑ Y : Fin m → C, F Y :=
  Equiv.sum_comp ((Fin.revPerm (n := m)).arrowCongr (Equiv.refl C)) F

/-- Reflection commutes with stacking and keeps the number of closed loops. -/
theorem stack_mirrorCast (hl : l = l') (hm : m = m') (hp : p = p')
    {f : Fin l ⊕ Fin m → Fin l ⊕ Fin m} {g : Fin m ⊕ Fin p → Fin m ⊕ Fin p}
    (hf : IsPairing f ∅) (hg : IsPairing g ∅) :
    stack (mirrorCast hl hm f) (mirrorCast hm hp g) =
      (mirrorCast hl hp (stack f g).1, (stack f g).2) := by
  subst hl hm hp
  classical
  have hmf := isPairing_mirrorCast (rfl : l = l) (rfl : m = m) hf
  have hmg := isPairing_mirrorCast (rfl : m = m) (rfl : p = p) hg
  have e1 := colMatrix_mul (C := Bool) hmf hmg
  have e2 : colMatrix Bool (mirrorCast rfl rfl f) * colMatrix Bool (mirrorCast rfl rfl g) =
      2 ^ (stack f g).2 • colMatrix Bool (mirrorCast rfl rfl (stack f g).1) := by
    ext X Z
    rw [Matrix.mul_apply, Matrix.smul_apply, colMatrix_mirrorCast]
    simp only [colMatrix_mirrorCast]
    have k1 := congrFun (congrFun (colMatrix_mul (C := Bool) hf hg) (fun i => X i.rev))
      (fun j => Z j.rev)
    rw [Matrix.mul_apply, Matrix.smul_apply, Fintype.card_bool] at k1
    rw [← k1]
    exact sum_comp_rev (fun Y => colMatrix Bool f (fun i => X i.rev) Y *
      colMatrix Bool g Y (fun j => Z j.rev))
  rw [e1, Fintype.card_bool] at e2
  obtain ⟨h1, h2⟩ := eq_of_pow_smul_colMatrix_eq (isPairing_stack hmf hmg)
    (isPairing_mirrorCast rfl rfl (isPairing_stack hf hg)) e2
  exact Prod.ext h2 h1

/-- Reflection does not change the number of loops of the closure. -/
theorem closureLoops_mirrorCast (hn : n = n') {f : Fin n ⊕ Fin n → Fin n ⊕ Fin n}
    (hf : IsPairing f ∅) : closureLoops (mirrorCast hn hn f) = closureLoops f := by
  subst hn
  have h1 := sum_colMatrix_diag (C := Bool) (isPairing_mirrorCast (rfl : n = n) (rfl : n = n) hf)
  have h2 := sum_colMatrix_diag (C := Bool) hf
  simp only [colMatrix_mirrorCast] at h1
  rw [sum_comp_rev (fun c => colMatrix Bool f c c), h2, Fintype.card_bool] at h1
  exact (Nat.pow_right_injective (le_refl 2) h1).symm

/-- The reflection of the identity pairing is the identity pairing. -/
theorem mirrorCast_idPartner (n : ℕ) : mirrorCast rfl rfl (idPartner n) = idPartner n := by
  funext x
  obtain ⟨x, rfl⟩ := (mirrorEquiv (rfl : n = n) (rfl : n = n)).surjective x
  rw [mirrorCast_apply]
  rcases x with i | i <;> rfl

/-- Reflecting a point twice gives it back. -/
theorem mirrorEquiv_mirrorEquiv (x : Fin m ⊕ Fin n) :
    mirrorEquiv rfl rfl (mirrorEquiv (rfl : m = m) (rfl : n = n) x) = x := by
  rcases x with i | j
  · rw [mirrorEquiv_inl, mirrorEquiv_inl]; simp
  · rw [mirrorEquiv_inr, mirrorEquiv_inr]; simp

/-- The reflected pairing at a point, without the inverse. -/
theorem mirrorCast_rfl_apply (f : Fin m ⊕ Fin n → Fin m ⊕ Fin n) (x : Fin m ⊕ Fin n) :
    mirrorCast rfl rfl f x = mirrorEquiv rfl rfl (f (mirrorEquiv rfl rfl x)) := by
  unfold mirrorCast
  rw [mirrorEquiv_symm]

/-- The reflection of the points of two strips placed side by side: the strips change places
and each is reflected. -/
theorem mirrorEquiv_tensorEquiv (v : (Fin m ⊕ Fin n) ⊕ (Fin m' ⊕ Fin n')) :
    mirrorEquiv (Nat.add_comm m m') (Nat.add_comm n n') (tensorEquiv m n m' n' v) =
      tensorEquiv m' n' m n
        (Sum.swap (Sum.map (mirrorEquiv rfl rfl) (mirrorEquiv rfl rfl) v)) := by
  rcases v with (i | j) | (i | j)
  · rw [tensorEquiv_inl_inl, mirrorEquiv_inl, Sum.map_inl, Sum.swap_inl, mirrorEquiv_inl,
      tensorEquiv_inr_inl]
    exact congrArg Sum.inl (Fin.ext (by simp; omega))
  · rw [tensorEquiv_inl_inr, mirrorEquiv_inr, Sum.map_inl, Sum.swap_inl, mirrorEquiv_inr,
      tensorEquiv_inr_inr]
    exact congrArg Sum.inr (Fin.ext (by simp; omega))
  · rw [tensorEquiv_inr_inl, mirrorEquiv_inl, Sum.map_inr, Sum.swap_inr, mirrorEquiv_inl,
      tensorEquiv_inl_inl]
    exact congrArg Sum.inl (Fin.ext (by simp; omega))
  · rw [tensorEquiv_inr_inr, mirrorEquiv_inr, Sum.map_inr, Sum.swap_inr, mirrorEquiv_inr,
      tensorEquiv_inl_inr]
    exact congrArg Sum.inr (Fin.ext (by simp; omega))

/-- The reflection of two pairings placed side by side: the reflected pairings placed side by
side in the other order. -/
theorem mirrorCast_tensorPartner (f : Fin m ⊕ Fin n → Fin m ⊕ Fin n)
    (g : Fin m' ⊕ Fin n' → Fin m' ⊕ Fin n') :
    mirrorCast (Nat.add_comm m m') (Nat.add_comm n n') (tensorPartner f g) =
      tensorPartner (mirrorCast rfl rfl g) (mirrorCast rfl rfl f) := by
  funext x
  obtain ⟨w, rfl⟩ := (tensorEquiv m' n' m n).surjective x
  have hv : tensorEquiv m' n' m n w = mirrorEquiv (Nat.add_comm m m') (Nat.add_comm n n')
      (tensorEquiv m n m' n'
        (Sum.swap (Sum.map (mirrorEquiv rfl rfl) (mirrorEquiv rfl rfl) w))) := by
    rw [mirrorEquiv_tensorEquiv]
    congr 1
    rcases w with u | u <;> simp [mirrorEquiv_mirrorEquiv]
  rw [tensorPartner_apply]
  conv_lhs => rw [hv]
  rw [mirrorCast_apply, tensorPartner_apply, mirrorEquiv_tensorEquiv]
  congr 1
  rcases w with u | u <;> simp [mirrorCast_rfl_apply]

end raw

namespace Diagram

variable {l l' m m' n n' p p' : ℕ}

/-- The left-right reflection of a diagram, read on a strip whose numbers of points are given
as equal numbers. -/
def mirrorCast (hm : m = m') (hn : n = n') (d : Diagram m n) : Diagram m' n' :=
  ⟨TemperleyLiebB.mirrorCast hm hn d.1, d.2.mirrorCast hm hn⟩

/-- Reflecting a diagram twice gives it back. -/
theorem mirrorCast_mirrorCast (hm : m = m') (hn : n = n') (d : Diagram m n) :
    (d.mirrorCast hm hn).mirrorCast hm.symm hn.symm = d :=
  Subtype.ext (TemperleyLiebB.mirrorCast_mirrorCast hm hn d.1)

/-- Reflection commutes with stacking. -/
theorem mirrorCast_comp (hl : l = l') (hm : m = m') (hp : p = p') (a : Diagram l m)
    (b : Diagram m p) :
    (a.mirrorCast hl hm).comp (b.mirrorCast hm hp) = (a.comp b).mirrorCast hl hp :=
  Subtype.ext (congrArg Prod.fst (stack_mirrorCast hl hm hp a.isPairing b.isPairing))

/-- Stacking reflected diagrams closes as many loops as stacking the diagrams. -/
theorem mirrorCast_loops (hl : l = l') (hm : m = m') (hp : p = p') (a : Diagram l m)
    (b : Diagram m p) : (a.mirrorCast hl hm).loops (b.mirrorCast hm hp) = a.loops b :=
  congrArg Prod.snd (stack_mirrorCast hl hm hp a.isPairing b.isPairing)

/-- Reflection does not change the number of loops of the closure of a diagram. -/
theorem closureLoops_mirrorCast (hn : n = n') (a : Diagram n n) :
    (a.mirrorCast hn hn).closureLoops = a.closureLoops :=
  TemperleyLiebB.closureLoops_mirrorCast hn a.isPairing

/-- The reflection of two diagrams placed side by side: the reflected diagrams placed side by
side in the other order. -/
theorem mirrorCast_tensor (a : Diagram m n) (b : Diagram m' n') :
    (a.tensor b).mirrorCast (Nat.add_comm m m') (Nat.add_comm n n') =
      (b.mirrorCast rfl rfl).tensor (a.mirrorCast rfl rfl) :=
  Subtype.ext (mirrorCast_tensorPartner a.1 b.1)

/-- The reflection of the identity diagram is the identity diagram. -/
theorem mirrorCast_id (n : ℕ) : (Diagram.id n).mirrorCast rfl rfl = Diagram.id n :=
  Subtype.ext (mirrorCast_idPartner n)

end Diagram

section linear

variable {k : Type*} [CommRing k] {l l' m m' n n' p p' : ℕ}

/-- The left-right reflection, extended linearly to combinations of diagrams. -/
noncomputable def mirrorLin (hm : m = m') (hn : n = n') :
    (Diagram m n →₀ k) →ₗ[k] (Diagram m' n' →₀ k) :=
  Finsupp.lmapDomain k k (Diagram.mirrorCast hm hn)

/-- The reflection of a diagram with a coefficient. -/
theorem mirrorLin_single (hm : m = m') (hn : n = n') (d : Diagram m n) (r : k) :
    mirrorLin hm hn (Finsupp.single d r) = Finsupp.single (d.mirrorCast hm hn) r := by
  simp [mirrorLin, Finsupp.lmapDomain_apply]

/-- Reflecting a combination of diagrams twice gives it back. -/
theorem mirrorLin_mirrorLin (hm : m = m') (hn : n = n') (x : Diagram m n →₀ k) :
    mirrorLin hm.symm hn.symm (mirrorLin hm hn x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single d r => rw [mirrorLin_single, mirrorLin_single, Diagram.mirrorCast_mirrorCast]

/-- Reflection commutes with composition. -/
theorem mirrorLin_compose (δ : k) (hl : l = l') (hm : m = m') (hp : p = p')
    (x : Diagram l m →₀ k) (y : Diagram m p →₀ k) :
    mirrorLin hl hp (compose δ x y) = compose δ (mirrorLin hl hm x) (mirrorLin hm hp y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
  | single a r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp [h₁, h₂]
    | single b r' =>
      rw [compose_single_single, mirrorLin_single, mirrorLin_single, mirrorLin_single,
        compose_single_single, Diagram.mirrorCast_comp, Diagram.mirrorCast_loops]

/-- Reflection does not change the Markov trace. -/
theorem markovTrace_mirrorLin (δ : k) (hn : n = n') (x : Diagram n n →₀ k) :
    markovTrace k δ n' (mirrorLin hn hn x) = markovTrace k δ n x := by
  have key : ∀ x : Diagram n n →₀ k,
      (Finsupp.lift k k (Diagram n' n') fun d => δ ^ d.closureLoops) (mirrorLin hn hn x) =
        (Finsupp.lift k k (Diagram n n) fun d => δ ^ d.closureLoops) x := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | single d r =>
      rw [mirrorLin_single]
      simp only [Finsupp.lift_apply, Finsupp.sum_single_index, zero_mul, smul_eq_mul,
        Diagram.closureLoops_mirrorCast]
  exact key x

/-- The reflection of a juxtaposition: the reflected factors in the other order. -/
theorem mirrorLin_tensorLin (x : Diagram m n →₀ k) (y : Diagram m' n' →₀ k) :
    mirrorLin (Nat.add_comm m m') (Nat.add_comm n n') (tensorLin x y) =
      tensorLin (mirrorLin rfl rfl y) (mirrorLin rfl rfl x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
  | single a r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp [h₁, h₂]
    | single b r' =>
      rw [tensorLin_single_single, mirrorLin_single, mirrorLin_single, mirrorLin_single,
        tensorLin_single_single, Diagram.mirrorCast_tensor, mul_comm]

/-- Transfer from the right to the left strands for a family of functions on the endomorphism
combinations that is invariant under reflection: if adding `c` strands on the right keeps the
pairing with everything zero, then so does adding `c` strands on the left. -/
theorem tensorLin_id_left_eq_zero_of_mirror (δ : k) (c : ℕ)
    (tr : ∀ n : ℕ, (Diagram n n →₀ k) → k)
    (htr : ∀ {n n' : ℕ} (hn : n = n') (z : Diagram n n →₀ k), tr n' (mirrorLin hn hn z) = tr n z)
    (hR : ∀ {m n : ℕ} (x : Diagram m n →₀ k),
      (∀ y : Diagram n m →₀ k, tr n (compose δ y x) = 0) →
      ∀ y : Diagram (n + c) (m + c) →₀ k,
        tr (n + c) (compose δ y (tensorLin x (Finsupp.single (Diagram.id c) 1))) = 0)
    {m n : ℕ} (x : Diagram m n →₀ k)
    (hx : ∀ y : Diagram n m →₀ k, tr n (compose δ y x) = 0)
    (y : Diagram (c + n) (c + m) →₀ k) :
    tr (c + n) (compose δ y (tensorLin (Finsupp.single (Diagram.id c) 1) x)) = 0 := by
  have hmm : ∀ z : Diagram m n →₀ k, mirrorLin rfl rfl (mirrorLin rfl rfl z) = z :=
    fun z => mirrorLin_mirrorLin rfl rfl z
  have hx' : ∀ y : Diagram n m →₀ k, tr n (compose δ y (mirrorLin rfl rfl x)) = 0 := by
    intro y
    have e : compose δ y (mirrorLin rfl rfl x) =
        mirrorLin rfl rfl (compose δ (mirrorLin rfl rfl y) x) := by
      rw [mirrorLin_compose δ rfl rfl rfl, mirrorLin_mirrorLin rfl rfl y]
    rw [e, htr]
    exact hx _
  have h2 := hR (mirrorLin rfl rfl x) hx'
  have h3 : tensorLin (Finsupp.single (Diagram.id c) 1) x =
      mirrorLin (Nat.add_comm m c) (Nat.add_comm n c)
        (tensorLin (mirrorLin rfl rfl x) (Finsupp.single (Diagram.id c) 1)) := by
    rw [mirrorLin_tensorLin, mirrorLin_single, Diagram.mirrorCast_id, hmm]
  have h4 : y = mirrorLin (Nat.add_comm n c) (Nat.add_comm m c)
      (mirrorLin (Nat.add_comm n c).symm (Nat.add_comm m c).symm y) :=
    (mirrorLin_mirrorLin (Nat.add_comm n c).symm (Nat.add_comm m c).symm y).symm
  rw [h3, h4, ← mirrorLin_compose δ (Nat.add_comm n c) (Nat.add_comm m c) (Nat.add_comm n c), htr]
  exact h2 _

end linear

section negligible

open CategoryTheory

universe u

variable {k : Type u} [CommRing k] {δ : k}

/-- If the negligible morphisms of the Temperley–Lieb category are closed under adding `c`
strands on the right, then they are closed under adding `c` strands on the left. -/
theorem isNegligible_tensorHom_id_left (c : ℕ)
    (hR : ∀ {m n : ℕ} (x : TLCat.obj k δ m ⟶ TLCat.obj k δ n), IsNegligible k δ x →
      IsNegligible k δ (tensorHom x (𝟙 (TLCat.obj k δ c))))
    {m n : ℕ} (x : TLCat.obj k δ m ⟶ TLCat.obj k δ n) (hx : IsNegligible k δ x) :
    IsNegligible k δ (tensorHom (𝟙 (TLCat.obj k δ c)) x) :=
  fun y => tensorLin_id_left_eq_zero_of_mirror δ c (fun n z => markovTrace k δ n z)
    (fun hn z => markovTrace_mirrorLin δ hn z) (fun x hx y => hR x hx y) x hx y

end negligible

end TemperleyLiebB
