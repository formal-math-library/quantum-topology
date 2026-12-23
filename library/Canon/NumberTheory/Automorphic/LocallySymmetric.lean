import Canon.AlgebraicTopology.Manifold.PoincareDuality
import Canon.Published3.Covering.Transfer
import Canon.RepresentationTheory.Smooth.SphericalHecke.Basic
import Mathlib.NumberTheory.HeckeRing.Defs
import Mathlib.NumberTheory.NumberField.AdeleRing
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.Commensurable
import Mathlib.Topology.Instances.Matrix
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.CategoryTheory.Functor.OfSequence

open CategoryTheory Limits Opposite TopologicalSpace NumberField IsDedekindDomain TensorProduct

namespace Matrix.GeneralLinearGroup

variable (n : ℕ)

/-- The integral points `GL_n(ℤ) ⊆ GL_n(ℚ)`.
See more: Milne, Introduction to Shimura Varieties, §A.3, unnumbered (p. 151).
Catalogue: nt-con-congruence-completion-and-arithmetic-completion-of-an-arithm. -/
def integralSubgroup : Subgroup (GL (Fin n) ℚ) :=
  (Matrix.GeneralLinearGroup.map (n := Fin n) (Int.castRingHom ℚ)).range

/-- The principal congruence subgroup `Γ(N) = {g ∈ GL_n(ℤ) | g ≡ 1 mod N}` inside `GL_n(ℚ)`.
See more: Milne, Introduction to Shimura Varieties, §A.3, unnumbered (p. 151).
Catalogue: nt-con-congruence-completion-and-arithmetic-completion-of-an-arithm. -/
def principalCongruenceSubgroup (N : ℕ) : Subgroup (GL (Fin n) ℚ) :=
  (Matrix.GeneralLinearGroup.map (n := Fin n) (Int.castRingHom (ZMod N))).ker.map
    (Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ))

variable {n} (G : Subgroup (GL (Fin n) ℚ))

/-- `H` is arithmetic in `G(ℚ)`: `H ≤ G` is commensurable with `G(ℤ) = G ∩ GL_n(ℤ)`.
See more: Milne, Introduction to Shimura Varieties, §A.3, unnumbered (p. 151).
Catalogue: nt-con-congruence-completion-and-arithmetic-completion-of-an-arithm. -/
def IsArithmeticSubgroup (H : Subgroup (GL (Fin n) ℚ)) : Prop :=
  H ≤ G ∧ H.Commensurable (G ⊓ integralSubgroup n)

/-- `H` is a congruence subgroup of `G(ℚ)`: `H ≤ G` contains some `G ∩ Γ(N)`, `N ≥ 1`, with
finite index. See more: Milne, Introduction to Shimura Varieties, §A.3, unnumbered (p. 151).
Catalogue: nt-con-congruence-completion-and-arithmetic-completion-of-an-arithm. -/
def IsCongruenceSubgroup (H : Subgroup (GL (Fin n) ℚ)) : Prop :=
  H ≤ G ∧ ∃ N : ℕ, 0 < N ∧ G ⊓ principalCongruenceSubgroup n N ≤ H ∧
    (G ⊓ principalCongruenceSubgroup n N).relIndex H ≠ 0

end Matrix.GeneralLinearGroup

namespace Subgroup

variable {Γ : Type*} [Group Γ]

/-- The completion of `Γ` for the topology with basic neighbourhoods `𝓢` of `1`: compatible
families `(x_H ∈ Γ/H)_{H ∈ 𝓢}` of left cosets.
See more: Milne, Introduction to Shimura Varieties, §A.3, unnumbered (p. 151).
Catalogue: nt-con-congruence-completion-and-arithmetic-completion-of-an-arithm. -/
def CosetCompletion (𝓢 : Set (Subgroup Γ)) : Type _ :=
  {x : ∀ H : 𝓢, Γ ⧸ (H : Subgroup Γ) //
    ∀ H K : 𝓢, ∀ h : (H : Subgroup Γ) ≤ K, Subgroup.quotientMapOfLE h (x H) = x K}

/-- The inverse-limit topology on `Γ̂`: each `Γ/H` discrete, the product topology on the
families, the subspace topology on the compatible ones.
See more: Milne, Introduction to Shimura Varieties, §A.3, unnumbered (p. 151).
Catalogue: nt-con-congruence-completion-and-arithmetic-completion-of-an-arithm. -/
instance (𝓢 : Set (Subgroup Γ)) : TopologicalSpace (CosetCompletion 𝓢) :=
  TopologicalSpace.induced (Subtype.val : CosetCompletion 𝓢 → ∀ H : 𝓢, Γ ⧸ (H : Subgroup Γ))
    (@Pi.topologicalSpace 𝓢 (fun H => Γ ⧸ (H : Subgroup Γ)) fun _ => ⊥)

/-- The canonical map `Γ → Γ̂`, `g ↦ (gH)_H`.
See more: Milne, Introduction to Shimura Varieties, §A.3, unnumbered (p. 151).
Catalogue: nt-con-congruence-completion-and-arithmetic-completion-of-an-arithm. -/
def toCosetCompletion (𝓢 : Set (Subgroup Γ)) (g : Γ) : CosetCompletion 𝓢 :=
  Subtype.mk (fun H => (g : Γ ⧸ (H : Subgroup Γ))) fun _ _ _ => rfl

/-- Restriction `Γ̂_𝓢 → Γ̂_𝓣` for `𝓣 ⊆ 𝓢`: forget the cosets at the subgroups outside `𝓣`.
See more: Milne, Introduction to Shimura Varieties, §A.3, unnumbered (p. 152).
Catalogue: nt-def-congruence-kernel. -/
def CosetCompletion.restrict {𝓢 𝓣 : Set (Subgroup Γ)} (h : 𝓣 ⊆ 𝓢) (x : CosetCompletion 𝓢) :
    CosetCompletion 𝓣 :=
  Subtype.mk (fun H => x.1 ⟨H.1, h H.2⟩) fun H K hHK => x.2 ⟨H.1, h H.2⟩ ⟨K.1, h K.2⟩ hHK

end Subgroup

namespace Matrix.GeneralLinearGroup

variable {n : ℕ} (G : Subgroup (GL (Fin n) ℚ))

/-- The arithmetic completion of `G(ℚ)`: for the arithmetic subgroups.
See more: Milne, Introduction to Shimura Varieties, §A.3, unnumbered (p. 151).
Catalogue: nt-con-congruence-completion-and-arithmetic-completion-of-an-arithm. -/
abbrev ArithmeticCompletion : Type :=
  Subgroup.CosetCompletion {H : Subgroup G | IsArithmeticSubgroup G (H.map G.subtype)}

/-- The congruence completion of `G(ℚ)`: for the congruence subgroups.
See more: Milne, Introduction to Shimura Varieties, §A.3, unnumbered (p. 151).
Catalogue: nt-con-congruence-completion-and-arithmetic-completion-of-an-arithm. -/
abbrev CongruenceCompletion : Type :=
  Subgroup.CosetCompletion {H : Subgroup G | IsCongruenceSubgroup G (H.map G.subtype)}

/-- The map `ArithmeticCompletion G → CongruenceCompletion G` extending the identity
of `G(ℚ)`: restriction to the congruence subgroups, all of which are arithmetic (`Γ(N)` has
finite index in `GL_n(ℤ)`; the inclusion is proved in the body).
See more: Milne, Introduction to Shimura Varieties, §A.3, unnumbered (p. 152).
Catalogue: nt-def-congruence-kernel. -/
def completionComparison : ArithmeticCompletion G → CongruenceCompletion G :=
  Subgroup.CosetCompletion.restrict fun H' hH' => by
    change IsCongruenceSubgroup G (H'.map G.subtype) at hH'
    change IsArithmeticSubgroup G (H'.map G.subtype)
    generalize H'.map G.subtype = H at hH' ⊢
    obtain ⟨hHG, N, hN, hle, hidx⟩ := hH'
    have : NeZero N := ⟨hN.ne'⟩
    set f := Matrix.GeneralLinearGroup.map (n := Fin n) (Int.castRingHom ℚ)
    set ρ := Matrix.GeneralLinearGroup.map (n := Fin n) (Int.castRingHom (ZMod N))
    have hf : Function.Injective f := fun a b hab => Units.ext (Matrix.ext fun i j =>
      Int.cast_injective (congrArg (fun x : GL (Fin n) ℚ => x i j) hab))
    have hΓZ : principalCongruenceSubgroup n N ≤ integralSubgroup n :=
      Subgroup.map_le_range _ _
    have hΓ : (principalCongruenceSubgroup n N).relIndex (integralSubgroup n) ≠ 0 := by
      have hZ : integralSubgroup n = Subgroup.map f ⊤ := MonoidHom.range_eq_map f
      have hP : principalCongruenceSubgroup n N = Subgroup.map f ρ.ker := rfl
      rw [hZ, hP, Subgroup.relIndex_map_map_of_injective _ _ hf, Subgroup.relIndex_top_right,
        Subgroup.index_ker]
      have : Finite (GL (Fin n) (ZMod N)) :=
        Finite.of_injective
          (fun u : GL (Fin n) (ZMod N) => (u : Matrix (Fin n) (Fin n) (ZMod N)))
          fun _ _ h => Units.ext h
      exact Nat.card_pos.ne'
    refine ⟨hHG, ?_⟩
    have h1 : H.Commensurable (G ⊓ principalCongruenceSubgroup n N) :=
      ⟨by rw [Subgroup.relIndex_eq_one.mpr hle]; exact one_ne_zero, hidx⟩
    have h2 : (G ⊓ principalCongruenceSubgroup n N).Commensurable (G ⊓ integralSubgroup n) := by
      refine ⟨?_, ?_⟩
      · rw [inf_comm G, inf_comm G]
        exact Subgroup.relIndex_inter_ne_zero hΓ G
      · rw [Subgroup.relIndex_eq_one.mpr (inf_le_inf_left G hΓZ)]
        exact one_ne_zero
    exact h1.trans h2

/-- The congruence kernel `C(G) = ker(arithmetic completion → congruence completion)`: the fibre
of `completionComparison` over the identity.
See more: Milne, Introduction to Shimura Varieties, §A.3, unnumbered (p. 152).
Catalogue: nt-def-congruence-kernel. -/
def congruenceKernel : Set (ArithmeticCompletion G) :=
  completionComparison G ⁻¹' {Subgroup.toCosetCompletion _ 1}

end Matrix.GeneralLinearGroup

/-- A Hecke action of level `K ≤ G` on an `R`-module `M`: an action of the Hecke algebra of the
Hecke pair `(K, G)`, given by the operators `T_g = [KgK]` of the double cosets. They multiply as
the double cosets do: `T_g T_h = ∑ c(x) T_x`, the sum over the double cosets `KxK`, where
`c = 1_{KgK} * 1_{KhK}` is the product in the Hecke algebra (`Subgroup.heckeConv`).
The assumption `IsHeckeTriple ⊤ K K` says that every `KgK` is a finite union of cosets of `K`; a
compact open subgroup `K` has this property.
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 5, prose.
Catalogue: nt-def-hecke-algebra-15. -/
structure HeckeAction {G : Type*} [Group G] (K : Subgroup G) [IsHeckeTriple (⊤ : Submonoid G) K K]
    (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M] where
  /-- The Hecke operator `T_g = [KgK]`. -/
  op : G → Module.End R M
  /-- `T_1 = 1`: the double coset `K1K = K` acts as the identity. -/
  op_one : op 1 = 1
  /-- `T_g` depends only on the double coset `KgK`. -/
  op_mul_mem : ∀ g, ∀ k ∈ K, ∀ k' ∈ K, op (k * g * k') = op g
  /-- `T_g T_h` is the operator of the product of `KgK` and `KhK` in the Hecke algebra. -/
  op_mul : ∀ g h, op g * op h = ∑ᶠ D : DoubleCoset.Quotient (K : Set G) K,
    K.heckeConv ℤ ((DoubleCoset.doubleCoset g K K).indicator 1)
      ((DoubleCoset.doubleCoset h K K).indicator 1) D.out • op D.out

namespace HeckeAction

variable {G : Type*} [Group G] {K : Subgroup G} [IsHeckeTriple (⊤ : Submonoid G) K K]
  {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- The Hecke algebra `T_K`: the subalgebra of `End_R(M)` generated by the Hecke operators.
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 5, prose.
Catalogue: nt-def-hecke-algebra-15. -/
def algebra (T : HeckeAction K R M) : Subalgebra R (Module.End R M) :=
  Algebra.adjoin R (Set.range T.op)

/-- Systems of Hecke eigenvalues `χ : S → 𝔽̄_p` of the operators `T_g`, `g ∈ S`, appearing in an
`𝔽_p`-module `M` (mod-`p` automorphic forms for `M = H^i(X_K; 𝔽_p)`, `S` the unramified
elements, whose `T_g` generate the unramified Hecke algebra): a common eigenvector `v ≠ 0` in
`𝔽̄_p ⊗ M` of the `T_g`, `g ∈ S`.
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 6, prose.
Catalogue: nt-def-mod-p-automorphic-form-for-gl-n. -/
def eigensystems {p : ℕ} [Fact p.Prime] {M' : Type*} [AddCommGroup M'] [Module (ZMod p) M']
    (T : HeckeAction K (ZMod p) M') (S : Set G) : Set (S → AlgebraicClosure (ZMod p)) :=
  {χ | ∃ v : AlgebraicClosure (ZMod p) ⊗[ZMod p] M', v ≠ 0 ∧
    ∀ g : S, (T.op g).baseChange (AlgebraicClosure (ZMod p)) v = χ g • v}

end HeckeAction

namespace NumberField

variable (F : Type) [Field F] [NumberField F] (n : ℕ)

/-- The diagonal embedding `GL_n(F) → GL_n(F ⊗ ℝ) × GL_n(𝔸_{F,f})`.
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 5, prose.
Catalogue: nt-def-locally-symmetric-space-3. -/
noncomputable def glDiagonal :
    GL (Fin n) F →* GL (Fin n) (InfiniteAdeleRing F) × GL (Fin n) (FiniteAdeleRing (𝓞 F) F) :=
  (Matrix.GeneralLinearGroup.map (algebraMap F _)).prod
    (Matrix.GeneralLinearGroup.map (algebraMap F _))

/-- `ℝ_{>0}K_∞ ⊆ GL_n(F ⊗ ℝ)`: generated by `K_∞` and the scalars in `ℝ_{>0} = closure ℚ_{>0}`.
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 5, prose.
Catalogue: nt-def-locally-symmetric-space-3. -/
noncomputable def glArchimedeanLevel (Kinf : Subgroup (GL (Fin n) (InfiniteAdeleRing F))) :
    Subgroup (GL (Fin n) (InfiniteAdeleRing F)) :=
  Subgroup.closure ((Kinf : Set _) ∪ {g | ∃ c : (InfiniteAdeleRing F)ˣ,
    (c : InfiniteAdeleRing F) ∈
      closure ((fun q : ℚ => algebraMap F (InfiniteAdeleRing F) q) '' Set.Ioi 0) ∧
    Matrix.GeneralLinearGroup.scalar (Fin n) c = g})

variable {F n} (Kinf : Subgroup (GL (Fin n) (InfiniteAdeleRing F)))
  (K : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)))

/-- The locally symmetric space `X_K = GL_n(F) \ GL_n(F ⊗ ℝ) × GL_n(𝔸_{F,f}) / ℝ_{>0}K_∞ × K`,
i.e. `GL_n(F) \ [D × GL_n(𝔸_{F,f})/K]` with `D = GL_n(F ⊗ ℝ)/ℝ_{>0}K_∞`.
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 5, prose.
Catalogue: nt-def-locally-symmetric-space-3. -/
def LocallySymmetricSpace : Type :=
  DoubleCoset.Quotient (SetLike.coe (glDiagonal F n).range)
    (SetLike.coe ((glArchimedeanLevel F n Kinf).prod K))

/-- `X_K` carries the quotient topology.
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 5, prose.
Catalogue: nt-def-locally-symmetric-space-3. -/
instance : TopologicalSpace (LocallySymmetricSpace Kinf K) :=
  inferInstanceAs (TopologicalSpace (_root_.Quotient (DoubleCoset.setoid
    (SetLike.coe (glDiagonal F n).range) (SetLike.coe ((glArchimedeanLevel F n Kinf).prod K)))))

end NumberField

namespace ComplementaryLemmas.LocallySymmetricSpace

open AlgebraicTopology

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
  (Kinf : Subgroup (GL (Fin n) (InfiniteAdeleRing F)))
  {K' K : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))}

/-- Right translation by `g ∈ GL_n(𝔸_{F,f})`: the map `X_{K'} → X_K`, `[x] ↦ [xg]`, for levels with
`K' ≤ gKg⁻¹`. For `g = 1` it is the projection `[x] ↦ [x]`.
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 5, prose.
Catalogue: nt-def-hecke-algebra-15. -/
noncomputable def translate (g : GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
    (h : K' ≤ K.map (MulAut.conj g).toMonoidHom) :
    C(LocallySymmetricSpace Kinf K', LocallySymmetricSpace Kinf K) where
  toFun := Quotient.map (· * (1, g)) fun a b hab => by
    obtain ⟨d, hd, k, hk, rfl⟩ := DoubleCoset.rel_iff.1 hab
    obtain ⟨l, hl, hkl⟩ := Subgroup.mem_map.1 (h (Subgroup.mem_prod.1 hk).2)
    refine DoubleCoset.rel_iff.2 ⟨d, hd, (k.1, l),
      Subgroup.mem_prod.2 ⟨(Subgroup.mem_prod.1 hk).1, hl⟩, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hkl
    ext1 <;> simp [← hkl, mul_assoc]
  continuous_toFun := (continuous_mul_const _).quotient_map' _

variable (K)

/-- The Hecke operator `[KgK]` on the singular cochains of `X_K`. It comes from the Hecke
correspondence `X_K ← X_{K ∩ gKg⁻¹} → X_K`, whose maps are `[x] ↦ [x]` and `[x] ↦ [xg]`: the
pull-back along `[x] ↦ [xg]`, followed by the transfer along the projection `[x] ↦ [x]`, that is,
by the sum over the lifts of a singular simplex.
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 5, prose.
Catalogue: nt-def-hecke-algebra-15. -/
noncomputable def heckeCochain {R : Type*} [CommRing R] {i : ℕ}
    (g : GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
    (φ : singularCochain (LocallySymmetricSpace Kinf K) R i) :
    singularCochain (LocallySymmetricSpace Kinf K) R i :=
  Published3.cochainTransfer
    (translate Kinf (K' := K ⊓ K.map (MulAut.conj g).toMonoidHom) (K := K) 1
      fun k hk => ⟨k, hk.1, by simp⟩)
    (singularCochainMap R R i (translate Kinf g inf_le_right) φ)

end ComplementaryLemmas.LocallySymmetricSpace

namespace NumberField

open AlgebraicTopology in
/-- The Hecke action on the singular cohomology `H^i(X_K; R)`: the operator `T_g = [KgK]` is the map
that the Hecke correspondence `X_K ← X_{K ∩ gKg⁻¹} → X_K` induces. So there is at most one such
action, and a type of actions is only a way to say that these maps are defined on cohomology and
multiply as double cosets do. They are and do for the source's `K`, which is compact open and small
enough for the projections `X_{K ∩ gKg⁻¹} → X_K` to be finite coverings. At other levels the sum of
a cocycle over the lifts of a simplex need not be a cocycle, and then there is no such action.
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 5, prose.
Catalogue: nt-def-hecke-algebra-15. -/
structure LocallySymmetricSpace.CohomologyHeckeAction {F : Type} [Field F] [NumberField F] {n : ℕ}
    (Kinf : Subgroup (GL (Fin n) (InfiniteAdeleRing F)))
    (K : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)))
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))) K K]
    (R : Type*) [CommRing R] (i : ℕ) extends
    HeckeAction K R (singularCohomologyB R (LocallySymmetricSpace Kinf K) R i) where
  /-- `T_g` takes the class of a cocycle `φ` to the class of `[KgK] φ`, again a cocycle. -/
  op_mk : ∀ g (φ : singularCocyclesB R (LocallySymmetricSpace Kinf K) R i),
    ∃ ψ : singularCocyclesB R (LocallySymmetricSpace Kinf K) R i,
      ψ.1 = ComplementaryLemmas.LocallySymmetricSpace.heckeCochain Kinf K g φ.1 ∧
        op g (Submodule.Quotient.mk φ) = Submodule.Quotient.mk ψ

/-- The infinitesimal character of a representation of `GL_n(F ⊗ ℝ)` (Harish-Chandra): for each
embedding `φ : F → ℂ` an `S_n`-orbit in `ℂ^n`, i.e. a multiset of `n` complex numbers.
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 5, prose.
Catalogue: nt-def-l-algebraic-automorphic-representation. -/
structure GLnInfinitesimalCharacter (F : Type) [Field F] (n : ℕ) where
  /-- The eigenvalues at the embedding `φ`. -/
  weight : (F →+* ℂ) → Multiset ℂ
  /-- There are `n` eigenvalues (with multiplicity) at each embedding. -/
  card_weight : ∀ φ, Multiset.card (weight φ) = n

/-- L-algebraic: the normalized infinitesimal character is integral at every infinite place.
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 5, prose.
Catalogue: nt-def-l-algebraic-automorphic-representation. -/
def GLnInfinitesimalCharacter.IsLAlgebraic {F : Type} [Field F] {n : ℕ}
    (χ : GLnInfinitesimalCharacter F n) : Prop :=
  ∀ φ, ∀ z ∈ χ.weight φ, ∃ m : ℤ, (m : ℂ) = z

end NumberField

/-- A tower of levels: spaces `S_K` for `K` in a preorder of levels (compact opens `K_p` at fixed
tame level `K^p`), with proper maps `S_{K'} → S_K` for `K' ≤ K`.
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 7 (display).
Catalogue: nt-def-completed-cohomology. -/
structure LevelTower (J : Type) [Preorder J] where
  /-- The space `S_K` at level `K`. -/
  space : J ⥤ TopCat.{0}
  /-- The transition maps `S_K → S_{K'}` (`K ≤ K'`) are proper. -/
  isProperMap_map : ∀ {K K' : J} (h : K ≤ K'), IsProperMap (space.map (homOfLE h))

namespace LevelTower

variable {J : Type} [Preorder J] (T : LevelTower J)

/-- Pairs `(K, L)`, `L ⊆ S_K` compact: `colim_K H^q_c(S_K) = colim_{(K,L)} H^q(S_K, S_K - L)`.
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 7 (display).
Catalogue: nt-def-completed-cohomology. -/
def LevelCompact : Type := Σ K : J, Compacts (T.space.obj K)

/-- `(K, L) ≤ (K', L')` iff `K' ≤ K` and `L` pulls back into `L'`.
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 7 (display).
Catalogue: nt-def-completed-cohomology. -/
instance : Preorder T.LevelCompact where
  le a b := b.1 ≤ a.1 ∧ ∀ h : b.1 ≤ a.1, T.space.map (homOfLE h) ⁻¹' (a.2 : Set _) ⊆ b.2
  le_refl a := ⟨le_rfl, fun h x hx => by
    have e : T.space.map (homOfLE h) = 𝟙 _ := T.space.map_id a.1
    rw [e] at hx; exact hx⟩
  le_trans a b c hab hbc := ⟨hbc.1.trans hab.1, fun h x hx => by
    have e : T.space.map (homOfLE h) =
      T.space.map (homOfLE hbc.1) ≫ T.space.map (homOfLE hab.1) := T.space.map_comp _ _
    have h1 : T.space.map (homOfLE hab.1) (T.space.map (homOfLE hbc.1) x) ∈ (a.2 : Set _) := by
      rw [e] at hx; exact hx
    have h2 : T.space.map (homOfLE hbc.1) x ∈ (b.2 : Set _) := hab.2 hab.1 h1
    exact hbc.2 hbc.1 h2⟩

/-- `(K, L) ↦ (S_K, S_K - L)`, contravariantly.
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 7 (display).
Catalogue: nt-def-completed-cohomology. -/
def levelPairs : T.LevelCompact ⥤ (Arrow TopCat.{0})ᵒᵖ where
  obj a := op (TopCat.pair (T.space.obj a.1) (a.2 : Set (T.space.obj a.1))ᶜ)
  map {a b} f := (TopCat.pairRestrict (T.space.obj b.1)
      (Set.compl_subset_compl.2 ((leOfHom f).2 (leOfHom f).1)) ≫
    TopCat.preimagePairMap (T.space.map (homOfLE (leOfHom f).1)) (a.2 : Set _)).op
  map_id a := Quiver.Hom.unop_inj (Arrow.hom_ext _ _
    (TopCat.hom_ext (ContinuousMap.ext fun x => Subtype.ext
      (congrArg (fun φ : T.space.obj a.1 ⟶ _ => φ x.1) (T.space.map_id a.1))))
    (TopCat.hom_ext (ContinuousMap.ext fun x =>
      congrArg (fun φ : T.space.obj a.1 ⟶ _ => φ x) (T.space.map_id a.1))))
  map_comp := @fun _ _ c f g => Quiver.Hom.unop_inj (Arrow.hom_ext _ _
    (TopCat.hom_ext (ContinuousMap.ext fun x => Subtype.ext (congrArg
      (fun φ : T.space.obj c.1 ⟶ _ => φ x.1)
      (T.space.map_comp (homOfLE (leOfHom g).1) (homOfLE (leOfHom f).1)))))
    (TopCat.hom_ext (ContinuousMap.ext fun x => congrArg (fun φ : T.space.obj c.1 ⟶ _ => φ x)
      (T.space.map_comp (homOfLE (leOfHom g).1) (homOfLE (leOfHom f).1)))))

/-- The change of coefficients `H^q(X, A; π) → H^q(X, A; π')` along `g : π → π'`.
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 7 (display).
Catalogue: nt-def-completed-cohomology. -/
noncomputable def coeffMap {π π' : ModuleCat.{0} ℤ} (g : π ⟶ π') (q : ℤ) :
    TopCat.relativeSingularCohomologyFunctor ℤ π q ⟶
      TopCat.relativeSingularCohomologyFunctor ℤ π' q :=
  Functor.whiskerLeft ((TopCat.normalizedSingularChainFunctor ℤ).mapArrow.op ⋙ (coker _).op)
    (Functor.whiskerRight
      { app := fun C => C.unop.homCochainComplexMap g
        naturality := by intros; ext; rfl } (HomologicalComplex.homologyFunctor _ _ q))

/-- `colim_{K_p} H^q_c(S_{K_p}; π)`, as one colimit over the pairs `(K, L)`.
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 7 (display).
Catalogue: nt-def-completed-cohomology. -/
noncomputable def towerCohomology (π : ModuleCat.{0} ℤ) (q : ℤ) : ModuleCat.{0} ℤ :=
  colimit (T.levelPairs ⋙ TopCat.relativeSingularCohomologyFunctor ℤ π q)

/-- The inverse system `m ↦ colim_{K_p} H^q_c(S_{K_p}; ℤ/p^m)` along `ℤ/p^{m+1} → ℤ/p^m`.
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 7 (display).
Catalogue: nt-def-completed-cohomology. -/
noncomputable def completedCohomologySystem (p : ℕ) (q : ℤ) : ℕᵒᵖ ⥤ ModuleCat.{0} ℤ :=
  Functor.ofOpSequence (X := fun m => T.towerCohomology (ModuleCat.of ℤ (ZMod (p ^ m))) q)
    fun m => colimMap (Functor.whiskerLeft T.levelPairs (coeffMap (ModuleCat.ofHom
      (ZMod.castHom (pow_dvd_pow p m.le_succ) (ZMod (p ^ m))).toAddMonoidHom.toIntLinearMap) q))

/-- Completed cohomology `H̃^q_{c,K^p} = lim_m colim_{K_p} H^q_c(S_{K_pK^p}; ℤ/p^m)`.
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 7 (display).
Catalogue: nt-def-completed-cohomology. -/
noncomputable def completedCohomology (p : ℕ) (q : ℤ) : ModuleCat.{0} ℤ :=
  limit (T.completedCohomologySystem p q)

end LevelTower
