/-
Homeomorphisms that change the height.
-/
import Canon.Lemmas.StatementNotions.PLTopology.Germs

/-!
# Homeomorphisms that change the height

A homeomorphism between two sets of heights acts on the first coordinate of real tuples.
-/

open Set Topology PLTopology

noncomputable section

namespace PLBlob

section Components

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {N : ℕ} {P : Set V}

theorem isPL_const {Q : Set W} (c : Q) : IsPL fun _ : P => c :=
  isPL_of_affine continuous_const (AffineMap.const ℝ V c.1) fun _ => rfl

theorem isPL_apply_zero {P : Set (Fin (N + 1) → ℝ)} {Q : Set ℝ} {f : P → Q}
    (hf : ∀ x, (f x).1 = x.1 0) : IsPL f :=
  (isPL_iff_isPLOn (f' := fun x : Fin (N + 1) → ℝ => x 0) fun x => (hf x).symm).2
    fun _ _ => ⟨univ, Filter.univ_mem, isPLOn_apply 0 _⟩

theorem isPL_tail {P : Set (Fin (N + 1) → ℝ)} {Q : Set (Fin N → ℝ)} {f : P → Q}
    (hf : ∀ x, (f x).1 = Fin.tail x.1) : IsPL f :=
  (isPL_iff_isPLOn (f' := fun x : Fin (N + 1) → ℝ => Fin.tail x) fun x => (hf x).symm).2
    fun _ _ => ⟨univ, Filter.univ_mem, isPLOn_pi fun i => isPLOn_apply i.succ _⟩

/-- A map with piecewise-linear components is piecewise linear. -/
theorem isPL_cons {Q : Set (Fin (N + 1) → ℝ)} {I : Set ℝ} {R : Set (Fin N → ℝ)} {f : P → Q}
    {g : P → I} {h : P → R} (hg : IsPL g) (hh : IsPL h)
    (hf : ∀ x, (f x).1 = Fin.cons (g x).1 (h x).1) : IsPL f := by
  obtain ⟨G, hG⟩ := exists_extension g
  obtain ⟨H, hH⟩ := exists_extension h
  refine (isPL_iff_isPLOn (f' := fun x => (Fin.cons (G x) (H x) : Fin (N + 1) → ℝ)) fun x => by
    rw [hf, hG, hH]).2 fun x hx => ?_
  obtain ⟨U, hU, hGU⟩ := (isPL_iff_isPLOn hG).1 hg x hx
  obtain ⟨U', hU', hHU⟩ := (isPL_iff_isPLOn hH).1 hh x hx
  refine ⟨U ∩ U', Filter.inter_mem hU hU', isPLOn_pi fun i => Fin.cases ?_ (fun i => ?_) i⟩
  · exact hGU.mono inter_subset_left
  · exact (isPLOn_apply i univ).comp (hHU.mono inter_subset_right) fun _ _ => trivial

theorem cons_tail_eq {q : Fin (N + 1) → ℝ} {m : ℝ} (h : q 0 = m) : Fin.cons m (Fin.tail q) = q :=
  h ▸ Fin.cons_self_tail q

end Components

variable {N : ℕ} {I I' : Set ℝ}

/-- The map of the heights `f`. -/
def heightMap (N : ℕ) (f : I → I') (q : {q : Fin (N + 1) → ℝ | q 0 ∈ I}) :
    {q : Fin (N + 1) → ℝ | q 0 ∈ I'} :=
  ⟨Fin.cons (f ⟨q.1 0, q.2⟩).1 (Fin.tail q.1), (f ⟨q.1 0, q.2⟩).2⟩

theorem isPL_heightMap {f : I → I'} (hf : IsPL f) : IsPL (heightMap N f) :=
  isPL_cons (hf.comp (isPL_apply_zero (f := fun q => ⟨q.1 0, q.2⟩) fun _ => rfl))
    (isPL_tail (Q := univ) (f := fun q => ⟨Fin.tail q.1, trivial⟩) fun _ => rfl) fun _ => rfl

theorem heightMap_heightMap {f : I → I'} {g : I' → I} (h : ∀ x, g (f x) = x)
    (q : {q : Fin (N + 1) → ℝ | q 0 ∈ I}) : heightMap N g (heightMap N f q) = q :=
  Subtype.ext ((congrArg (fun r : I => (Fin.cons r.1 (Fin.tail q.1) : Fin (N + 1) → ℝ))
    (h ⟨q.1 0, q.2⟩)).trans (Fin.cons_self_tail q.1))

/-- A homeomorphism of the heights. -/
def heightHomeo (N : ℕ) (f : PLHomeo I I') :
    PLHomeo {q : Fin (N + 1) → ℝ | q 0 ∈ I} {q : Fin (N + 1) → ℝ | q 0 ∈ I'} where
  toFun := heightMap N f
  invFun := heightMap N f.symm
  left_inv := heightMap_heightMap f.symm_apply_apply
  right_inv := heightMap_heightMap f.apply_symm_apply
  continuous_toFun := (isPL_heightMap f.isPL).continuous
  continuous_invFun := (isPL_heightMap f.symm.isPL).continuous
  isPL_toFun := isPL_heightMap f.isPL
  isPL_invFun := isPL_heightMap f.symm.isPL

end PLBlob
