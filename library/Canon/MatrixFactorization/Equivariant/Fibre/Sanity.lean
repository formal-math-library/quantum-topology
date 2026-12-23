import Canon.MatrixFactorization.Equivariant.Fibre
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.PushAdjunction
import Canon.Lemmas.FurtherTheory.OblomkovSlice.Convolution
import Canon.Lemmas.MatrixFactorization.ProductSpace
import Canon.Lemmas.OblomkovRozansky.ReducedTriple
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.SourceProjections
import Canon.OblomkovRozansky.Convolution
import Canon.OblomkovRozansky.ReducedSpace
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Examples of projections

The projection `𝒳_(ℓ+1) → 𝒳_ℓ` of Oblomkov and Rozansky that forgets a copy splits off that copy of
`G × 𝔫`, on which only the forgotten copy of the Borel subgroup acts; for `ℓ = 2` these are their
`π₁₂`, `π₂₃` and `π₁₃`, with their relation between the potentials.  Up to automorphisms of the
target there are no other projections `𝒳_(ℓ+1) → 𝒳_ℓ`, and different copies give different ones; the
natural projections that forget several copies are composed of these.  Their maps `π₁₂°`, `π₂₃°` and
`π₁₃°` of the slices are projections as well; in `π₁₃°` another copy acts on the fibre too.

The first projection of a product is a projection.  In every projection a point of the source is a
point of the target with a point of the fibre, the forgotten copy fixes the target, invariant
functions on the fibre are invariant on the source, and the functions on the source are the tensor
product of those on the two factors; the derived quotient along it depends on the map alone, not on
the splitting.  A map of spaces need not be a projection.
-/

noncomputable section

open CategoryTheory OblomkovRozansky FurtherTheory.GSlice
open scoped TensorProduct

namespace MatrixFactorization.ProjectionSanity

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
  {S' : BorelSpace G R₀ n (ℓ + 1)} {S : BorelSpace G R₀ n ℓ}

/-- A point of the source is a point of the target with a point of the fibre. -/
theorem existsUnique_point (P : BorelSpace.Projection S' S) (x : S.Point) (y : P.fibre.Point) :
    ∃! z, P.toFun z = x ∧ (P.equiv z).2 = y := by
  refine ⟨P.equiv.symm (x, y), ⟨by rw [P.toFun_eq, Equiv.apply_symm_apply],
    by rw [Equiv.apply_symm_apply]⟩, fun z hz => ?_⟩
  rw [Equiv.eq_symm_apply]
  exact Prod.ext ((P.toFun_eq z).symm.trans hz.1) hz.2

/-- A projection is surjective as soon as its fibre has a point. -/
theorem toFun_surjective (P : BorelSpace.Projection S' S) (y : P.fibre.Point) :
    Function.Surjective P.toFun := fun x =>
  let ⟨z, hz, _⟩ := existsUnique_point P x y
  ⟨z, hz.1⟩

/-- The forgotten copy is not among those that the map keeps. -/
theorem copy_notMem (P : BorelSpace.Projection S' S) : P.copy ∉ Set.range P.copies := by
  rw [P.copies_eq]
  rintro ⟨k, hk⟩
  exact Fin.succAbove_ne P.copy k hk

/-- The forgotten copy fixes the points of the target. -/
theorem forgotten_fixes_base (P : BorelSpace.Projection S' S) (b : borelSubgroup n)
    (z : S'.Point) :
    P.toFun (((1, Function.update 1 P.copy b, 1) : EquivGroup G n (ℓ + 1)) • z) = P.toFun z := by
  have e : restrictHom G n P.copies
      ((1, Function.update 1 P.copy b, 1) : EquivGroup G n (ℓ + 1)) = 1 :=
    Prod.ext rfl (Prod.ext (funext fun k => by simp [restrictHom, P.copies_eq]) rfl)
  rw [P.map_smul, e, one_smul]

/-- The pullback of a function on the target is invariant under the forgotten copy. -/
theorem base_invariant (P : BorelSpace.Projection S' S) (a : S.Point → ℂ) (b : borelSubgroup n)
    (z : S'.Point) :
    a (P.toFun (((1, Function.update 1 P.copy b, 1) : EquivGroup G n (ℓ + 1)) • z)) =
      a (P.toFun z) :=
  congrArg a (forgotten_fixes_base P b z)

/-- The functions on the source are the tensor product of those on the target and on the fibre. -/
theorem exists_tensorEquiv (P : BorelSpace.Projection S' S) :
    ∃ e : S.ring ⊗[ℂ] P.fibre.ring ≃ₐ[ℂ] S'.ring,
      ∀ (a : S.ring) (c : P.fibre.ring) (z : S'.Point),
        (e (a ⊗ₜ c)).1 z = a.1 (P.toFun z) * c.1 (P.equiv z).2 := by
  let e : prodRing S.ring P.fibre.ring ≃ₐ[ℂ] S'.ring :=
    { toFun := fun f => ⟨fun z => f.1 (P.equiv z), P.mem_ring_of_mem_prodRing f.2⟩
      invFun := fun a => ⟨fun p => a.1 (P.equiv.symm p), (P.ring_iff a.1).1 a.2⟩
      left_inv := fun f => Subtype.ext (funext fun p => congrArg f.1 (P.equiv.apply_symm_apply p))
      right_inv := fun a => Subtype.ext (funext fun z => congrArg a.1 (P.equiv.symm_apply_apply z))
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  exact ⟨(prodRingEquiv S.ring P.fibre.ring).trans e, fun a c z => by rw [P.toFun_eq]; rfl⟩

/-- An invariant function on the fibre is invariant on the source. -/
theorem fibre_invariant (P : BorelSpace.Projection S' S) (c : P.fibre.Point → ℂ)
    (hc : ∀ (h : EquivGroup G n (ℓ + 1)) (y : P.fibre.Point), c (h • y) = c y)
    (h : EquivGroup G n (ℓ + 1)) (z : S'.Point) : c (P.equiv (h • z)).2 = c (P.equiv z).2 := by
  rw [P.equiv_smul, hc]

/-- A regular function on the fibre is regular on the source. -/
theorem fibre_regular (P : BorelSpace.Projection S' S) (c : P.fibre.Point → ℂ)
    (hc : c ∈ P.fibre.ring) : (fun z => c (P.equiv z).2) ∈ S'.ring :=
  P.mem_ring_of_mem_prodRing (snd_mem_prodRing hc)

/-- When target and fibre have only constant functions, so has the source. -/
theorem ring_eq_bot (P : BorelSpace.Projection S' S) (hS : S.ring = ⊥) (hF : P.fibre.ring = ⊥) :
    S'.ring = ⊥ := by
  refine eq_bot_iff.2 fun a ha => ?_
  have h := (P.ring_iff a).1 ha
  have : prodRing S.ring P.fibre.ring = ⊥ := by
    rw [hS, hF]
    refine eq_bot_iff.2 (Algebra.adjoin_le ?_)
    rintro f (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩) <;>
    · obtain ⟨r, rfl⟩ := Algebra.mem_bot.1 hg
      exact Algebra.mem_bot.2 ⟨r, rfl⟩
  rw [this] at h
  obtain ⟨r, hr⟩ := Algebra.mem_bot.1 h
  refine Algebra.mem_bot.2 ⟨r, funext fun z => ?_⟩
  simpa using congrFun hr (P.equiv z)

/-- The product of a space with `ℓ` copies of the Borel subgroup, on which a further copy `k` acts
trivially, and of any space with `ℓ + 1` copies projects to the first factor, and this is a
projection. -/
theorem exists_fst (S : BorelSpace G R₀ n ℓ) (k : Fin (ℓ + 1)) (F : BorelSpace G R₀ n (ℓ + 1)) :
    ∃ P : BorelSpace.Projection ((S.withCopies (Fin.succAboveOrderEmb k)).prod F) S,
      P.copy = k ∧ P.fibre = F ∧ ∀ z, P.toFun z = z.1 :=
  ⟨{ copy := k
     fibre := F
     equiv := Equiv.refl _
     equiv_smul := fun _ _ => rfl
     ring_iff := fun _ => Iff.rfl }, rfl, rfl, fun _ => rfl⟩

section Reduced

open FurtherTheory ReducedTriple
open LinearAlgebraicGroup (regularFunctions)

/-- **The reduced spaces.**  The map `π̄₁₃ (X, g₁₂, g₂₃, Y) = (X, g₁₂ g₂₃, Y)` from `𝒳̄_3` to `𝒳̄_2`
forgets the middle copy of `B`, and the regular functions on `𝒳̄_3` are the tensor product of those
on `𝒳̄_2`, pulled back, and of those on `G`. -/
theorem exists_reduced_tensorEquiv (n : ℕ) : (reducedProjection n).copy = 1 ∧
    (∀ p : TriplePoint n, (reducedProjection n).toFun p =
      (.mk p.1.X (p.1.g * p.2) p.1.Y p.1.upper p.1.strictlyUpper : ReducedPoint n)) ∧
    ∃ e : (reducedSpace n).ring ⊗[ℂ] regularFunctions (Fin n) ℂ ≃ₐ[ℂ] (tripleSpace n).ring,
      ∀ (a : (reducedSpace n).ring) (c : regularFunctions (Fin n) ℂ) (p : TriplePoint n),
        (e (a ⊗ₜ c)).1 p = a.1 ((reducedProjection n).toFun p) * c.1 p.1.g :=
  ⟨rfl, fun _ => rfl, exists_tensorEquiv (reducedProjection n)⟩

end Reduced

/-- Right adjoints to the pullbacks along equal maps are isomorphic. -/
theorem nonempty_iso_of_adj {F : S.Point → ℂ} {φ φ' : BorelSpace.Morphism S' S} (h : φ = φ')
    {R : (MixedFactorization S' fun z => F (φ.toFun z)) ⥤ MixedFactorization S F}
    {R' : (MixedFactorization S' fun z => F (φ'.toFun z)) ⥤ MixedFactorization S F}
    (a : φ.pullback ⊣ R) (a' : φ'.pullback ⊣ R') :
    Nonempty (R ≅ EquivariantFactorization.ofPotentialEq (fun z => by rw [h]) ⋙ R') := by
  subst h
  exact ⟨a.rightAdjointUniq a'⟩

/-- The choice of the splitting does not matter: two projections with the same map give isomorphic
derived quotients. -/
theorem nonempty_push_iso (P P' : BorelSpace.Projection S' S) (h : P.toMap = P'.toMap)
    (F : S.Point → ℂ) :
    Nonempty (P.push (F := F) ≅
      EquivariantFactorization.ofPotentialEq
        (fun z => by rw [← P.toMap_eq_toMorphism, h, P'.toMap_eq_toMorphism]) ⋙ P'.push) :=
  nonempty_iso_of_adj (by rw [← P.toMap_eq_toMorphism, h, P'.toMap_eq_toMorphism])
    (FurtherTheory.pullbackPushAdjunction P F) (FurtherTheory.pullbackPushAdjunction P' F)

/-- The projections that forget the last, the first and the middle copy of `𝒳_3` are `π₁₂`, `π₂₃`
and `π₁₃`: they keep the matrix and the named copies of `G × 𝔫`. -/
theorem forget_values (z : (configurationSpace n 3).Point) :
    (forgetCopy n 2 2).toFun z = ⟨z.X, ![z.g 0, z.g 1], ![z.Y 0, z.Y 1], fun k => by
        fin_cases k
        exacts [z.Y_strict 0, z.Y_strict 1]⟩ ∧
      (forgetCopy n 2 0).toFun z = ⟨z.X, ![z.g 1, z.g 2], ![z.Y 1, z.Y 2], fun k => by
        fin_cases k
        exacts [z.Y_strict 1, z.Y_strict 2]⟩ ∧
      (forgetCopy n 2 1).toFun z = ⟨z.X, ![z.g 0, z.g 2], ![z.Y 0, z.Y 2], fun k => by
        fin_cases k
        exacts [z.Y_strict 0, z.Y_strict 2]⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;> refine ConfigPoint.ext rfl (funext fun k => ?_) (funext fun k => ?_) <;>
    fin_cases k <;> rfl

/-- The groups project along with the spaces: `π₁₂`, `π₂₃` and `π₁₃` are equivariant along the
projections `G × B³ → G × B²` that keep the named copies of `B`. -/
theorem forget_equivariant (g : GL (Fin n) ℂ) (b₁ b₂ b₃ : borelSubgroup n) (t : ℂˣ × ℂˣ)
    (z : (configurationSpace n 3).Point) :
    (forgetCopy n 2 2).toFun (((g, ![b₁, b₂, b₃], t) : EquivGroup _ n 3) • z) =
        ((g, ![b₁, b₂], t) : EquivGroup _ n 2) • (forgetCopy n 2 2).toFun z ∧
      (forgetCopy n 2 0).toFun (((g, ![b₁, b₂, b₃], t) : EquivGroup _ n 3) • z) =
        ((g, ![b₂, b₃], t) : EquivGroup _ n 2) • (forgetCopy n 2 0).toFun z ∧
      (forgetCopy n 2 1).toFun (((g, ![b₁, b₂, b₃], t) : EquivGroup _ n 3) • z) =
        ((g, ![b₁, b₃], t) : EquivGroup _ n 2) • (forgetCopy n 2 1).toFun z := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [BorelSpace.Morphism.map_smul] <;> congr 1 <;>
    refine Prod.ext rfl (Prod.ext (funext fun k => ?_) rfl) <;> fin_cases k <;> rfl

/-- The projections carry the potential to two functions and their sum. -/
theorem forget_potential (z : (configurationSpace n 3).Point) :
    potential n ((forgetCopy n 2 2).toFun z) + potential n ((forgetCopy n 2 0).toFun z) =
      potential n ((forgetCopy n 2 1).toFun z) :=
  potential_proj_add n z

/-- The fibre coordinate of `π₁₃` is the middle copy of `G × 𝔫`. -/
theorem forget_middle_fibre (z : (configurationSpace n 3).Point) :
    ((forgetCopy n 2 1).equiv z).2.1.g 0 = z.g 1 ∧ ((forgetCopy n 2 1).equiv z).2.1.Y 0 = z.Y 1 :=
  ⟨rfl, rfl⟩

/-- On the fibre `G × 𝔫` of `π₁₃` the middle copy of the Borel subgroup acts, and the first and the
last do not: `h` turns `(g, Y)` into `(h g b⁻¹, Ad_b Y)`, scaled by the torus, for the middle
`b`. -/
theorem forget_middle_fibre_smul (h : EquivGroup (GL (Fin n) ℂ) n 3)
    (y : (forgetCopy n 2 1).fibre.Point) :
    (h • y).1.g 0 = h.1 * y.1.g 0 * (h.2.1 1 : GL (Fin n) ℂ)⁻¹ ∧
      (h • y).1.Y 0 = ((h.2.2.1 ^ 2 * h.2.2.2 ^ 2 : ℂˣ) : ℂ) •
        ((h.2.1 1 : GL (Fin n) ℂ).val * y.1.Y 0 * ((h.2.1 1 : GL (Fin n) ℂ)⁻¹).val) :=
  ⟨rfl, rfl⟩

/-- Every projection `𝒳_(ℓ+1) → 𝒳_ℓ` forgets a copy of `G × 𝔫`, up to an automorphism of `𝒳_ℓ`. -/
theorem eq_forget_up_to_automorphism
    (P : BorelSpace.Projection (configurationSpace n (ℓ + 1)) (configurationSpace n ℓ)) :
    ∃ θ θ' : BorelSpace.Morphism (configurationSpace n ℓ) (configurationSpace n ℓ),
      (∀ w, θ.toFun (θ'.toFun w) = w) ∧ (∀ w, θ'.toFun (θ.toFun w) = w) ∧
        ∀ z, P.toFun z = θ.toFun ((forgetCopy n ℓ P.copy).toFun z) :=
  FurtherNotions.OblomkovRozansky.exists_eq_forgetCopy P

/-- Every projection `𝒳_3 → 𝒳_2` is `π₁₂`, `π₂₃` or `π₁₃`, followed by an automorphism of `𝒳_2`. -/
theorem eq_pi_up_to_automorphism
    (P : BorelSpace.Projection (configurationSpace n 3) (configurationSpace n 2)) :
    ∃ θ θ' : BorelSpace.Morphism (configurationSpace n 2) (configurationSpace n 2),
      (∀ w, θ.toFun (θ'.toFun w) = w) ∧ (∀ w, θ'.toFun (θ.toFun w) = w) ∧
        ((∀ z, P.toFun z = θ.toFun ((forgetCopy n 2 2).toFun z)) ∨
          (∀ z, P.toFun z = θ.toFun ((forgetCopy n 2 0).toFun z)) ∨
          ∀ z, P.toFun z = θ.toFun ((forgetCopy n 2 1).toFun z)) := by
  obtain ⟨θ, θ', h, h', hP⟩ := eq_forget_up_to_automorphism P
  refine ⟨θ, θ', h, h', ?_⟩
  generalize P.copy = k at hP
  fin_cases k
  exacts [Or.inr (Or.inl hP), Or.inr (Or.inr hP), Or.inl hP]

/-- The projections that forget different copies are different, also up to automorphisms of the
target. -/
theorem forget_copy_inj {k k' : Fin (ℓ + 1)}
    {θ : ConfigPoint (n + 1) ℓ → ConfigPoint (n + 1) ℓ}
    (h : ∀ z, (forgetCopy (n + 1) ℓ k).toFun z = θ ((forgetCopy (n + 1) ℓ k').toFun z)) :
    k = k' := by
  by_contra hk
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (Ne.symm hk)
  let b : GL (Fin (n + 1)) ℂ := (borelDiag fun _ => Units.mk0 2 two_ne_zero : borelSubgroup (n + 1))
  let u (c : GL (Fin (n + 1)) ℂ) : Fin (ℓ + 1) → GL (Fin (n + 1)) ℂ := Function.update 1 k' c
  let z (c : GL (Fin (n + 1)) ℂ) : ConfigPoint (n + 1) (ℓ + 1) := ⟨0, u c, 0, fun _ _ _ _ => rfl⟩
  have e : (forgetCopy (n + 1) ℓ k').toFun (z b) = (forgetCopy (n + 1) ℓ k').toFun (z 1) := by
    refine ConfigPoint.ext rfl (funext fun i => ?_) rfl
    show u b (k'.succAbove i) = u 1 (k'.succAbove i)
    have hi := Fin.succAbove_ne k' i
    simp only [u, Function.update_of_ne hi]
  have e' : u b (k.succAbove j) = u 1 (k.succAbove j) :=
    congrArg (fun w : ConfigPoint (n + 1) ℓ => w.g j)
      ((h (z b)).trans ((congrArg θ e).trans (h (z 1)).symm))
  rw [hj] at e'
  simp only [u, Function.update_self] at e'
  simpa [b] using congrArg (fun g : GL (Fin (n + 1)) ℂ => g.val 0 0) e'

/-- The natural projection that keeps the copies named by `c`, such as `π₂₃ : 𝒳_4 → 𝒳_2`. -/
def keepCopies {m m' : ℕ} (c : Fin m ↪o Fin m') (z : ConfigPoint n m') : ConfigPoint n m :=
  ⟨z.X, z.g ∘ c, z.Y ∘ c, fun _ => z.Y_strict _⟩

/-- A natural projection that forgets at least one copy is a projection that forgets one copy,
followed by a natural projection. -/
theorem keepCopies_eq_comp {m : ℕ} (c : Fin m ↪o Fin (ℓ + 1)) (hm : m ≤ ℓ) :
    ∃ (k : Fin (ℓ + 1)) (c' : Fin m ↪o Fin ℓ), ∀ z : ConfigPoint n (ℓ + 1),
      keepCopies c z = keepCopies c' ((forgetCopy n ℓ k).toFun z) := by
  obtain ⟨k, hk⟩ : ∃ k, k ∉ Set.range c := by
    by_contra! h
    have := Fintype.card_le_of_surjective c h
    simp at this
    omega
  have hc : ∀ j, ∃ i, k.succAbove i = c j := fun j =>
    Fin.exists_succAbove_eq fun h => hk ⟨j, h⟩
  choose c' hc' using hc
  refine ⟨k, OrderEmbedding.ofStrictMono c' fun i j hij => ?_, fun z => ?_⟩
  · rw [← (Fin.strictMono_succAbove k).lt_iff_lt, hc', hc']
    exact c.strictMono hij
  · exact ConfigPoint.ext rfl (funext fun j => congrArg z.g (hc' j).symm)
      (funext fun j => congrArg z.Y (hc' j).symm)

/-- The fibre of every projection `𝒳_(ℓ+1) → 𝒳_ℓ` is the forgotten copy of `G × 𝔫`, with its regular
functions and with its action of the forgotten copy of the Borel subgroup and of `T_sc`. -/
theorem fibre_eq_forgotten_copy
    (P : BorelSpace.Projection (configurationSpace n (ℓ + 1)) (configurationSpace n ℓ)) :
    ∃ e : P.fibre.Point ≃ (forgetCopy n ℓ P.copy).fibre.Point,
      (∀ a, a ∈ (forgetCopy n ℓ P.copy).fibre.ring ↔ (fun y => a (e y)) ∈ P.fibre.ring) ∧
      ∀ (b : borelSubgroup n) (t : ℂˣ × ℂˣ) (y : P.fibre.Point),
        e (((1, Function.update 1 P.copy b, t) : EquivGroup (GL (Fin n) ℂ) n (ℓ + 1)) • y) =
          ((1, Function.update 1 P.copy b, t) : EquivGroup (GL (Fin n) ℂ) n (ℓ + 1)) • e y :=
  FurtherNotions.OblomkovRozansky.exists_fibre_equiv_copyFibre P

/-- The projection `π₁₃°` of the slices of `𝒳_3` and `𝒳_2` forgets the middle copy and carries
`(X, g₁₂, g₂₃, Y₁, Y₂, Y₃)` to `(X, g₁₂ g₂₃, Y₁, Y₃)`. -/
theorem slice_projection (p : SlicePoint n 2) :
    (slicePi13 n).copy = 1 ∧ (slicePi13 n).toFun p =
      (⟨p.X, fun _ => p.g 0 * p.g 1, fun k => p.Y ((1 : Fin 3).succAbove k),
        fun _ => p.Y_strict _⟩ : SlicePoint n 1) :=
  ⟨rfl, slicePi13_apply p⟩

/-- The map `π₁₂°` of the slices is a projection that forgets the last copy.  It carries
`(X, g₁₂, g₂₃, Y₁, Y₂, Y₃)` to `(X, g₁₂, Y₁, Y₂)`. -/
theorem slice_projection_last (n : ℕ) :
    ∃ P : (sliceSpace n 2).Projection (sliceSpace n 1), P.copy = 2 ∧ ∀ p : SlicePoint n 2,
      P.toFun p = (⟨p.X, fun _ => p.g 0, fun k => p.Y k.castSucc,
        fun _ => p.Y_strict _⟩ : SlicePoint n 1) :=
  ⟨sliceProjection (forgetCopy n 2 2) fun _ => rfl, rfl, slicePi12_apply⟩

/-- The exchange of the first two copies of the Borel subgroup. -/
def exchangeCopies (n : ℕ) : EquivGroup Unit n 3 →* EquivGroup Unit n 3 where
  toFun h := (h.1, h.2.1 ∘ Equiv.swap 0 1, h.2.2)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The exchange of the first two copies of the Borel subgroup is regular. -/
theorem comp_exchangeCopies_mem {a : EquivGroup Unit n 3 → ℂ}
    (ha : a ∈ equivGroupRing unitFunctions n 3) :
    (fun h => a (exchangeCopies n h)) ∈ equivGroupRing unitFunctions n 3 := by
  induction ha using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ((⟨c, hc, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | hy
    · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨c, hc, rfl⟩)))
    · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(Equiv.swap 0 1 p.1, p.2), rfl⟩)))
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨(Equiv.swap 0 1 p.1, p.2), rfl⟩))
    · refine Algebra.subset_adjoin (Or.inr ?_)
      rcases hy with rfl | rfl | rfl | rfl <;> simp [exchangeCopies]
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- The exchange of the first two copies of `G × 𝔫` in `𝒳_3`. -/
def exchangePoint (z : (configurationSpace n 3).Point) : (configurationSpace n 3).Point :=
  (⟨ConfigPoint.X z, ConfigPoint.g z ∘ Equiv.swap 0 1, ConfigPoint.Y z ∘ Equiv.swap 0 1,
    fun _ => ConfigPoint.Y_strict z _⟩ : ConfigPoint n 3)

/-- The exchange of the first two copies is an involution. -/
theorem exchangePoint_exchangePoint (z : (configurationSpace n 3).Point) :
    exchangePoint (exchangePoint z) = z :=
  ConfigPoint.ext rfl (funext fun k => congrArg (ConfigPoint.g z) (Equiv.swap_apply_self 0 1 k))
    (funext fun k => congrArg (ConfigPoint.Y z) (Equiv.swap_apply_self 0 1 k))

/-- The exchange of the first two copies permutes the copies of the Borel subgroup. -/
theorem exchangePoint_smul (h : EquivGroup (GL (Fin n) ℂ) n 3)
    (z : (configurationSpace n 3).Point) : exchangePoint (h • z) =
      ((h.1, h.2.1 ∘ Equiv.swap 0 1, h.2.2) : EquivGroup (GL (Fin n) ℂ) n 3) • exchangePoint z :=
  rfl

/-- The exchange of the first two copies is regular. -/
theorem comp_exchangePoint_mem {a : (configurationSpace n 3).Point → ℂ}
    (ha : a ∈ (configurationSpace n 3).ring) :
    (fun z => a (exchangePoint z)) ∈ (configurationSpace n 3).ring := by
  induction ha using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨k, rfl⟩) | ⟨p, rfl⟩
    · exact X_mem_configRing p.1 p.2
    · exact g_mem_configRing (Equiv.swap 0 1 p.1) p.2.1 p.2.2
    · exact detInv_mem_configRing (Equiv.swap 0 1 k)
    · exact Y_mem_configRing (Equiv.swap 0 1 p.1) p.2.1 p.2.2
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- The exchange of the first two copies on the slice. -/
def exchangeSlice (n : ℕ) : (sliceSpace n 2).Point ≃ (sliceSpace n 2).Point :=
  Function.Involutive.toPerm (fun p => toSlice (exchangePoint (ofSlice p))) fun p => by
    let z := exchangePoint (ofSlice p)
    have h : toSlice (exchangePoint (frame z • ofSlice (toSlice z))) =
        toSlice (exchangePoint (ofSlice (toSlice z))) := by
      rw [exchangePoint_smul, toSlice_smul]
      exact one_smul _ _
    refine h.symm.trans ?_
    rw [frame_smul_ofSlice, exchangePoint_exchangePoint, toSlice_ofSlice]

/-- The projection `π₂₃°` of the slices: the exchange of the first two copies, followed by
`π₁₃°`. -/
def slicePi23Projection (n : ℕ) : (sliceSpace n 2).Projection (sliceSpace n 1) where
  copy := 0
  fibre :=
    { Point := (slicePi13 n).fibre.Point
      action := MulAction.compHom _ (exchangeCopies n)
      ring := (slicePi13 n).fibre.ring
      variety := (slicePi13 n).fibre.variety
      regular_inv := (slicePi13 n).fibre.regular_inv
      regular_smul := fun a ha => prodRing_comp_map (exchangeCopies n) id
        (fun _ => comp_exchangeCopies_mem) (fun _ h => h) ((slicePi13 n).fibre.regular_smul a ha) }
  equiv := (exchangeSlice n).trans (slicePi13 n).equiv
  equiv_smul h p := by
    have e : exchangeSlice n (h • p) = exchangeCopies n h • exchangeSlice n p := by
      show toSlice (exchangePoint (ofSlice (h • p))) = _
      rw [ofSlice_smul, exchangePoint_smul, toSlice_smul]
      rfl
    refine (congrArg (slicePi13 n).equiv e).trans
      (((slicePi13 n).equiv_smul _ _).trans (Prod.ext ?_ rfl))
    show restrictHom Unit n (Fin.succAboveOrderEmb 1) (exchangeCopies n h) • _ = _
    congr 1
    refine Prod.ext rfl (Prod.ext (funext fun k => ?_) rfl)
    fin_cases k <;> rfl
  ring_iff a := by
    have h : ∀ {b : (sliceSpace n 2).Point → ℂ}, b ∈ (sliceSpace n 2).ring →
        (fun p => b (exchangeSlice n p)) ∈ (sliceSpace n 2).ring := fun hb =>
      comp_ofSlice_mem (comp_exchangePoint_mem (comp_toSlice_mem hb))
    refine Iff.trans ⟨h, fun ha => ?_⟩
      ((slicePi13 n).ring_iff fun p => a ((exchangeSlice n).symm p))
    convert h ha using 1
    exact funext fun p => congrArg a ((exchangeSlice n).symm_apply_apply p).symm

/-- The map `π₂₃°` of the slices is a projection that forgets the first copy.  It carries
`(X, g₁₂, g₂₃, Y₁, Y₂, Y₃)` to `(Ad_(g₁₂)⁻¹ X, g₂₃, Y₂, Y₃)`. -/
theorem slice_projection_first (p : SlicePoint n 2) :
    (slicePi23Projection n).copy = 0 ∧ (slicePi23Projection n).toFun p =
      (⟨((p.g 0)⁻¹).val * p.X * (p.g 0).val, fun _ => p.g 1, fun k => p.Y k.succ,
        fun _ => p.Y_strict _⟩ : SlicePoint n 1) := by
  have h : (proj13 n).toFun (exchangePoint (ofSlice p)) = (proj23 n).toFun (ofSlice p) := by
    refine ConfigPoint.ext rfl (funext fun k => ?_) (funext fun k => ?_) <;> fin_cases k <;> rfl
  exact ⟨rfl, ((sliceMorphism_toSlice (proj13 n).toMorphism (exchangePoint (ofSlice p))).trans
    (congrArg toSlice h)).trans (slicePi23_apply p)⟩

/-- The source prints `Ad_(g₁₃)⁻¹ X` as the first entry of `π₁₃°`.  With this entry the potentials
pulled back along `π₁₂°` and `π₂₃°` do not add up to the one pulled back along `π₁₃°`. -/
theorem printed_entry_not_additive :
    ∃ p : SlicePoint 2 2,
      slicePotential 2 ((slicePi12 2).toFun p) + slicePotential 2 ((slicePi23 2).toFun p) ≠
        slicePotential 2 (⟨((p.g 0 * p.g 1)⁻¹).val * p.X * (p.g 0 * p.g 1).val,
          fun _ => p.g 0 * p.g 1, fun k => p.Y ((1 : Fin 3).succAbove k),
          fun _ => p.Y_strict _⟩ : SlicePoint 2 1) := by
  let g : GL (Fin 2) ℂ := borelDiag ![Units.mk0 2 two_ne_zero, 1]
  let p : SlicePoint 2 2 := ⟨Matrix.single 1 0 1, ![g, 1], Pi.single 0 (Matrix.single 0 1 1), by
    intro k i j h
    obtain rfl | hk := eq_or_ne k 0
    · rw [Pi.single_eq_same]
      exact Matrix.single_apply_of_ne _ _ _ _ _ (by omega)
    · rw [Pi.single_eq_of_ne hk, Matrix.zero_apply]⟩
  refine ⟨p, fun e => ?_⟩
  have h := ((congrArg (slicePotential 2) (slicePi13_apply p)).symm.trans
    (slicePotential_add p).symm).trans e
  simp [slicePotential, p, g, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.inv_def,
    Matrix.single_apply, show Finset.univ.erase (1 : Fin 2) = {0} from rfl] at h

/-- On its fibre `G × 𝔫` two copies of the Borel subgroup act: `(b₁, b₂, b₃)` turns `(g₁₂, Y₂)` into
`(b₁ g₁₂ b₂⁻¹, Ad_(b₂) Y₂)`, scaled by the torus. -/
theorem slice_fibre_smul (h : EquivGroup Unit n 3) (y : (slicePi13 n).fibre.Point) :
    (h • y).1.g 0 = (h.2.1 0 : GL (Fin n) ℂ) * y.1.g 0 * (h.2.1 1 : GL (Fin n) ℂ)⁻¹ ∧
      (h • y).1.Y 0 = ((h.2.2.1 ^ 2 * h.2.2.2 ^ 2 : ℂˣ) : ℂ) •
        ((h.2.1 1 : GL (Fin n) ℂ).val * y.1.Y 0 * ((h.2.1 1 : GL (Fin n) ℂ)⁻¹).val) :=
  ⟨rfl, rfl⟩

/-- A copy of the Borel subgroup that is kept may move the points of the fibre. -/
theorem exists_fibre_moved_by_kept_copy :
    ∃ (S' : BorelSpace Unit (⊤ : Subalgebra ℂ (Unit → ℂ)) 1 3)
      (S : BorelSpace Unit (⊤ : Subalgebra ℂ (Unit → ℂ)) 1 2) (P : BorelSpace.Projection S' S)
      (b : Fin 3 → borelSubgroup 1) (y : P.fibre.Point),
      b P.copy = 1 ∧ ((1, b, 1) : EquivGroup Unit 1 3) • y ≠ y := by
  let b : borelSubgroup 1 := borelDiag fun _ => Units.mk0 2 two_ne_zero
  let y : (slicePi13 1).fibre.Point := (⟨⟨0, 1, 0, fun _ _ _ _ => rfl⟩, rfl⟩ : flagFibre 1)
  refine ⟨sliceSpace 1 2, sliceSpace 1 1, slicePi13 1, Function.update 1 0 b, y, rfl, fun h => ?_⟩
  have h₁ := (slice_fibre_smul ((1, Function.update 1 0 b, 1) : EquivGroup Unit 1 3) y).1
  rw [h] at h₁
  have h₂ := congrArg (fun g : GL (Fin 1) ℂ => g.val 0 0) h₁
  simp [y, b] at h₂

/-- The map to the first copy is not a projection of `𝒳_2` that forgets the first copy. -/
theorem keep_first_not_forget_first :
    ¬ ∃ P : BorelSpace.Projection (configurationSpace 1 2) (configurationSpace 1 1),
      P.copy = 0 ∧ ∀ z : ConfigPoint 1 2, ConfigPoint.g (P.toFun z) 0 = z.g 0 := by
  rintro ⟨P, hP, hg⟩
  let b : borelSubgroup 1 := borelDiag fun _ => Units.mk0 2 two_ne_zero
  let z : ConfigPoint 1 2 := ⟨0, 1, 0, fun _ _ _ _ => rfl⟩
  let h : EquivGroup (GL (Fin 1) ℂ) 1 2 := (1, Function.update 1 P.copy b, 1)
  have e : ConfigPoint.g (P.toFun (h • z : ConfigPoint 1 2)) 0 = ConfigPoint.g (P.toFun z) 0 :=
    congrArg (fun w : ConfigPoint 1 1 => ConfigPoint.g w 0) (forgotten_fixes_base P b z)
  rw [hg, hg, smul_g] at e
  have e₀ := congrArg (fun g : GL (Fin 1) ℂ => g.val 0 0) e
  simp only [h, hP, Function.update_self, one_mul, z, Pi.one_apply] at e₀
  rw [← Subgroup.coe_inv,
    show b⁻¹ = borelDiag (fun _ => Units.mk0 2 two_ne_zero)⁻¹ from (map_inv borelDiag _).symm] at e₀
  simp at e₀

/-- The map `𝒳_2 → 𝒳_1` that keeps the first group element and puts both matrices to zero. -/
def dropMatrices : BorelSpace.Morphism (configurationSpace n 2) (configurationSpace n 1) where
  toFun z := ⟨0, fun _ => ConfigPoint.g z 0, 0, fun _ _ _ _ => rfl⟩
  copies := Fin.castSuccOrderEmb
  regular a ha := by
    change _ ∈ configRing n 2
    change a ∈ configRing n 1 at ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ((⟨q, rfl⟩ | ⟨q, rfl⟩) | ⟨k, rfl⟩) | ⟨q, rfl⟩
      · exact Subalgebra.zero_mem _
      · exact g_mem_configRing 0 q.2.1 q.2.2
      · exact detInv_mem_configRing 0
      · exact Subalgebra.zero_mem _
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
  map_smul h z := by
    refine ConfigPoint.ext ?_ (funext fun k => ?_) (funext fun k => ?_)
    · show (0 : Matrix (Fin n) (Fin n) ℂ) =
        (_ : ℂ) • (_ * (0 : Matrix (Fin n) (Fin n) ℂ) * _)
      simp
    · fin_cases k
      rfl
    · show (0 : Matrix (Fin n) (Fin n) ℂ) =
        (_ : ℂ) • (_ * (0 : Matrix (Fin n) (Fin n) ℂ) * _)
      simp

/-- It forgets the second copy, but it is not the map of a projection. -/
theorem dropMatrices_not_projection
    (P : BorelSpace.Projection (configurationSpace 1 2) (configurationSpace 1 1)) :
    P.toMap ≠ dropMatrices := by
  intro h
  let x : ConfigPoint 1 1 := ⟨1, 1, 0, fun _ _ _ _ => rfl⟩
  let z : ConfigPoint 1 2 := ⟨0, 1, 0, fun _ _ _ _ => rfl⟩
  obtain ⟨w, ⟨hw, -⟩, -⟩ := existsUnique_point P x (P.equiv z).2
  rw [h] at hw
  have e : (0 : Matrix (Fin 1) (Fin 1) ℂ) = 1 := congrArg ConfigPoint.X hw
  exact one_ne_zero e.symm

end MatrixFactorization.ProjectionSanity

end
