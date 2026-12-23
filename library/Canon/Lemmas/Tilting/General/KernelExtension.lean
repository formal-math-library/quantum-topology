/-
Extensions of the kernel of a map onto a quotient that is covered by a relative projective.
-/
import Canon.Lemmas.Tilting.ExtensionSplitting
import Canon.Lemmas.Tilting.Representation

/-!
# Extensions of a kernel

Let `U` be the restricted quantum group of a Cartan datum at a unit of a field `k`, let
`π : M → Q` be a homomorphism of `U`-modules and `p : P → Q` a surjection from a
finite-dimensional module of type 1 that factors through `π`.  If the extensions of `M` and of
the kernel of `p` by a module `S` split, then so do the extensions of the kernel of `π` by `S`
(`Tilting.ExtensionsSplit.ker_of_comp_eq`).  With `P` a relative projective cover this is the
consequence of the vanishing of the second extension group of `Q` by `S` that the criterion for
Weyl filtrations uses, proved directly on extensions: an extension of the kernel of `π` is
pulled back to the kernel of `p`, where it splits, and then glued to `P`.
-/

namespace Tilting

open QuantumGroup

universe v w

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {ζ : kˣ}
variable {Q M S : Type*} [AddCommGroup Q]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) Q] [AddCommGroup M]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M] [AddCommGroup S]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) S]
variable {P : Type v} [AddCommGroup P] [Module k P]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) P]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) P] [Module.Finite k P]

/-- The direct sum of two modules of type 1, in any two universes, is of type 1. -/
theorem isTypeOne_lsmul_prod {V V' : Type*} [AddCommGroup V] [Module k V]
    [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V]
    [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V] [AddCommGroup V']
    [Module k V'] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V']
    [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V']
    (hV : RestrictedUq.IsTypeOne (Algebra.lsmul k k V :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V))
    (hV' : RestrictedUq.IsTypeOne (Algebra.lsmul k k V' :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V')) :
    RestrictedUq.IsTypeOne (Algebra.lsmul k k (V × V') :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (V × V')) := by
  have e : (Algebra.lsmul k k (V × V') :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (V × V')) =
      Hopf.prodRep (Algebra.lsmul k k V) (Algebra.lsmul k k V') :=
    AlgHom.ext fun a => LinearMap.ext fun p => Prod.ext rfl rfl
  rw [e]
  exact RestrictedUq.IsTypeOne.prod hV hV'

/-- Let `π : M → Q` be a homomorphism and `p : P → Q` a surjection from a finite-dimensional
module of type 1 with `p = π ∘ g`.  If the extensions of `M` by `S` split and those of the
kernel of `p` by `S` split, then the extensions of the kernel of `π` by `S` split. -/
theorem ExtensionsSplit.ker_of_comp_eq
    (hP : RestrictedUq.IsTypeOne (Algebra.lsmul k k P :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k P))
    (π : M →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] Q)
    (p : P →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] Q) (hp : Function.Surjective p)
    (g : P →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] M) (hg : π ∘ₗ g = p)
    (hK : ExtensionsSplit.{max w v} C ζ (LinearMap.ker p) S)
    (hM : ExtensionsSplit.{max v w} C ζ M S) : ExtensionsSplit.{w} C ζ (LinearMap.ker π) S := by
  intro B' _ _ _ _ _ hB' i' p' hi' hp' hip'
  have hgp : ∀ y, π (g y) = p y := fun y => LinearMap.congr_fun hg y
  -- the restriction of `g` to the kernels
  let gK : LinearMap.ker p →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] LinearMap.ker π :=
    g.restrict (fun y hy => by
      rw [LinearMap.mem_ker] at hy ⊢
      rw [hgp, hy])
  -- the pullback of the extension to the kernel of `p`
  have hfinK : Module.Finite k (LinearMap.ker p) := finite_submodule _
  have hKt : RestrictedUq.IsTypeOne (Algebra.lsmul k k (LinearMap.ker p) :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (LinearMap.ker p)) :=
    RestrictedUq.IsTypeOne.of_injective (f := (LinearMap.ker p).subtype.restrictScalars k)
      (fun a => LinearMap.ext fun w => rfl) (LinearMap.ker p).injective_subtype hP
  let E : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) (B' × LinearMap.ker p) :=
    LinearMap.ker (p' ∘ₗ LinearMap.fst _ _ _ - gK ∘ₗ LinearMap.snd _ _ _)
  have hE : ∀ e : B' × LinearMap.ker p, e ∈ E ↔ p' e.1 = gK e.2 := fun e => by
    change p' e.1 - gK e.2 = 0 ↔ _
    rw [sub_eq_zero]
  have hfinE : Module.Finite k E := finite_submodule E
  have hEt : RestrictedUq.IsTypeOne (Algebra.lsmul k k E :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k E) :=
    RestrictedUq.IsTypeOne.of_injective (f := E.subtype.restrictScalars k)
      (fun a => LinearMap.ext fun w => rfl) E.injective_subtype (isTypeOne_lsmul_prod hB' hKt)
  let iE : S →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] E :=
    (LinearMap.inl _ _ _ ∘ₗ i').codRestrict E (fun c => by
      rw [hE]
      change p' (i' c) = gK 0
      rw [hip'.apply_apply_eq_zero, map_zero])
  let pE : E →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] LinearMap.ker p :=
    LinearMap.snd _ _ _ ∘ₗ E.subtype
  have hiE : Function.Injective iE := fun c c' h =>
    hi' (congrArg (fun e : E => e.1.1) h)
  have hpE : Function.Surjective pE := fun κ => by
    obtain ⟨b, hb⟩ := hp' (gK κ)
    exact ⟨⟨(b, κ), (hE _).2 hb⟩, rfl⟩
  have hipE : Function.Exact iE pE := by
    intro e
    constructor
    · intro he
      have h0 : e.1.2 = 0 := he
      have h1 : p' e.1.1 = 0 := by rw [(hE _).1 e.2, h0, map_zero]
      obtain ⟨c, hc⟩ := (hip' _).1 h1
      exact ⟨c, Subtype.ext (Prod.ext hc h0.symm)⟩
    · rintro ⟨c, rfl⟩
      rfl
  obtain ⟨sE, hsE⟩ := hK E hEt iE pE hiE hpE hipE
  let t : LinearMap.ker p →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] B' :=
    LinearMap.fst _ _ _ ∘ₗ E.subtype ∘ₗ sE
  have ht : ∀ κ, p' (t κ) = gK κ := fun κ => by
    have h1 := (hE _).1 (sE κ).2
    have h2 : (sE κ).1.2 = κ := LinearMap.congr_fun hsE κ
    rw [h2] at h1
    exact h1
  -- the glued extension of `M` by `S`
  let N : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) (P × B') :=
    LinearMap.range ((LinearMap.ker p).subtype.prod (-t))
  have hfinB : Module.Finite k ((P × B') ⧸ N) :=
    Module.Finite.of_surjective (N.mkQ.restrictScalars k) (Submodule.mkQ_surjective N)
  have hBt : RestrictedUq.IsTypeOne (Algebra.lsmul k k ((P × B') ⧸ N) :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k ((P × B') ⧸ N)) :=
    RestrictedUq.IsTypeOne.of_surjective (f := N.mkQ.restrictScalars k)
      (fun a => LinearMap.ext fun w => rfl) (Submodule.mkQ_surjective N)
      (isTypeOne_lsmul_prod hP hB')
  let q₀ : P × B' →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] M :=
    g.coprod ((LinearMap.ker π).subtype ∘ₗ p')
  have hq₀ : ∀ e : P × B', q₀ e = g e.1 + (p' e.2 : M) := fun e => rfl
  let q : (P × B') ⧸ N →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] M :=
    N.liftQ q₀ (by
      rintro _ ⟨κ, rfl⟩
      rw [LinearMap.mem_ker, hq₀]
      change g κ + (p' ((-t) κ) : M) = 0
      rw [LinearMap.neg_apply, map_neg, ht]
      change g κ + -g κ = 0
      rw [add_neg_cancel])
  let j : S →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] (P × B') ⧸ N :=
    N.mkQ ∘ₗ LinearMap.inr _ _ _ ∘ₗ i'
  have hj : Function.Injective j := by
    refine (injective_iff_map_eq_zero j).2 fun c hc => ?_
    obtain ⟨κ, hκ⟩ : ((0 : P), i' c) ∈ N := (Submodule.Quotient.mk_eq_zero N).1 hc
    have h1 : (κ : P) = 0 := congrArg Prod.fst hκ
    have h2 : (-t) κ = i' c := congrArg Prod.snd hκ
    have h3 : κ = 0 := Subtype.ext h1
    rw [h3, map_zero] at h2
    exact hi' (by rw [← h2, map_zero])
  have hq : Function.Surjective q := by
    intro m
    obtain ⟨y, hy⟩ := hp (π m)
    have hm : m - g y ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker, map_sub, hgp, hy, sub_self]
    obtain ⟨b, hb⟩ := hp' ⟨m - g y, hm⟩
    refine ⟨N.mkQ (y, b), ?_⟩
    change q₀ (y, b) = m
    rw [hq₀, hb]
    exact add_sub_cancel _ _
  have hjq : Function.Exact j q := by
    intro e
    obtain ⟨⟨y, b⟩, rfl⟩ := Submodule.mkQ_surjective N e
    constructor
    · intro he
      have h0 : g y + (p' b : M) = 0 := he
      have hy : y ∈ LinearMap.ker p := by
        rw [LinearMap.mem_ker, ← hgp, eq_neg_of_add_eq_zero_left h0, map_neg,
          LinearMap.mem_ker.1 (p' b).2, neg_zero]
      have h1 : p' (b + t ⟨y, hy⟩) = 0 := by
        rw [map_add, ht]
        refine Subtype.ext ?_
        change (p' b : M) + g y = 0
        rw [add_comm]
        exact h0
      obtain ⟨c, hc⟩ := (hip' _).1 h1
      refine ⟨c, ?_⟩
      change N.mkQ ((0 : P), i' c) = N.mkQ (y, b)
      rw [hc, ← sub_eq_zero, ← map_sub]
      refine (Submodule.Quotient.mk_eq_zero N).2 ⟨-⟨y, hy⟩, ?_⟩
      refine Prod.ext ?_ ?_
      · change -y = 0 - y
        rw [zero_sub]
      · change (-t) (-⟨y, hy⟩) = b + t ⟨y, hy⟩ - b
        rw [LinearMap.neg_apply, map_neg, neg_neg, add_sub_cancel_left]
    · rintro ⟨c, hc⟩
      rw [← hc]
      change g 0 + (p' (i' c) : M) = 0
      rw [map_zero, hip'.apply_apply_eq_zero, zero_add]
      rfl
  obtain ⟨s, hs⟩ := hM ((P × B') ⧸ N) hBt j q hj hq hjq
  -- a retraction of the glued extension restricts to the given one
  obtain ⟨r, hr⟩ : ∃ r : (P × B') ⧸ N →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] S,
      r ∘ₗ j = LinearMap.id :=
    ((hjq.split_tfae hj hq).out 0 1 rfl rfl).1 ⟨s, hs⟩
  have hr' : ∃ r' : B' →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] S,
      r' ∘ₗ i' = LinearMap.id :=
    ⟨r ∘ₗ N.mkQ ∘ₗ LinearMap.inr _ _ _, hr⟩
  exact ((hip'.split_tfae hi' hp').out 1 0 rfl rfl).1 hr'

end Tilting
