/-
The baby Verma module of a quantum group on a slice of the family of flags.
-/
import Canon.Lemmas.QuantumGroup.DCK.LatticeCentreHom
import Canon.Lemmas.QuantumGroup.DCK.RankOneLattice
import Canon.Lemmas.StatementNotions.GenusOne.HighestVector
import Canon.Lemmas.StatementNotions.GenusOne.RankOneSlice
import Canon.Lemmas.StatementNotions.GenusOne.SeparatedWeights

/-!
# The baby Verma module on a slice

Let `U` be the quantum group at a primitive `l`-th root of unity, `A` its centre, and `O` a local
ring over the functions `H` on the family of flags.  On a slice `O ⧸ J`, where the `l`-th powers of
the positive root vectors vanish, a baby Verma module has the central character `A → O ⧸ J`.  If an
element of rank one at the closed point gives an idempotent `e` of `H ⊗ U`, the module is, up to
torsion, that of the idempotent.

## Main results

* `StatementNotions.GenusOne.HalfRMatrix.IsRMatrix.exists_vermaAction`: the module over a domain.
* `StatementNotions.GenusOne.HalfRMatrix.IsRMatrix.exists_vermaSlice`: the presentation by `e`.
-/

noncomputable section

open ChainFactorization IsLocalRing Module Multiplicative Polynomial QuantumGroup TensorProduct Uq
open FurtherNotions.QuantumGroup.ReductiveDatum
open QuantumGroup.Uq.latticeSpecialization (monomial ofRootLattice)
open StatementNotions.SmallHopf (quantumTrace)

namespace StatementNotions.GenusOne

/-- Characters with the same squares and the same odd powers agree. -/
private theorem monoidHom_eq {Λ M : Type*} [AddCommGroup Λ] [CommMonoid M] {l : ℕ} (hl : Odd l)
    {c d : Multiplicative Λ →* M} (h2 : ∀ x, c (ofAdd (-(2 • x))) = d (ofAdd (-(2 • x))))
    (h : ∀ x, c (ofAdd x) ^ l = d (ofAdd x) ^ l) : c = d := by
  obtain ⟨m, rfl⟩ := hl
  refine MonoidHom.ext fun x => ?_
  have h1 : x = x ^ (2 * m + 1) * ofAdd (-(2 • m • x.toAdd)) := by
    change x.toAdd = (2 * m + 1) • x.toAdd + -(2 • m • x.toAdd)
    module
  rw [h1, map_mul, map_mul, map_pow, map_pow, h2]
  exact congrArg (· * _) (h x.toAdd)

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} [hq : Fact (G.IsFrobeniusOrder q)]
  {P : HalfRMatrix G q} {w : List I}

/-- **A baby Verma module over a domain** `B`: the centre `A` of the quantum group acts on it by its
values in `B`, and elements of `B ⊗ U` that act as `0` are torsion. -/
theorem HalfRMatrix.IsRMatrix.exists_vermaAction (hP : P.IsRMatrix) (hw : G.cartan.IsLongestWord w)
    (hg : IsGoodValue G.cartan q)
    -- the `l`-centre
    {Z : Type} [CommRing Z] [Algebra ℂ Z] [Algebra Z (latticeSpecialization ℂ G.weightDatum q)]
    [IsScalarTower ℂ Z (latticeSpecialization ℂ G.weightDatum q)]
    (hZ : Function.Injective (algebraMap Z (latticeSpecialization ℂ G.weightDatum q)))
    (hZ' : ∀ x, x ∈ (algebraMap Z (latticeSpecialization ℂ G.weightDatum q)).range ↔
      x ∈ Submodule.span ℂ (Set.range fun p =>
        monomial G.weightDatum G.isFiniteType hg hw (orderOf q • p)))
    -- the Harish-Chandra centre
    {h : torusInvariants ℂ (Subgroup.closure (Set.range (rootDatum G).reflection)) →ₐ[ℂ]
      latticeSpecialization ℂ G.weightDatum q}
    (hh : ∀ V, h ⟨repCharacter V, repCharacter_mem_torusInvariants V⟩ =
      entriesOf (P.matrix V) (quantumTrace G.twoRhoCoweight V))
    -- the centre `A` and its values in a domain
    {A B : Type} [CommRing A] [CommRing B] [IsDomain B] [Algebra Z A]
    [Algebra A (latticeSpecialization ℂ G.weightDatum q)]
    [IsScalarTower Z A (latticeSpecialization ℂ G.weightDatum q)] [Algebra A B] [Algebra Z B]
    [IsScalarTower Z A B] [Algebra ℂ B] [IsScalarTower ℂ Z B] {κ : AddMonoidAlgebra ℂ Λ →ₐ[ℂ] B}
    {a' : torusInvariants ℂ (Subgroup.closure (Set.range (rootDatum G).reflection)) → A}
    (ha' : ∀ f, algebraMap A (latticeSpecialization ℂ G.weightDatum q) (a' f) = h f ∧
      algebraMap A B (a' f) = κ f)
    (hA : Algebra.adjoin Z (Set.range a') = ⊤)
    (hE : ∀ z r, algebraMap Z (latticeSpecialization ℂ G.weightDatum q) z =
      ofRootLattice _ (deConciniKacSpecialization.posRootVector ℂ G.cartan q w r) ^ orderOf q →
        algebraMap Z B z = 0)
    (hK : ∀ z x, algebraMap Z (latticeSpecialization ℂ G.weightDatum q) z =
      latticeSpecialization.K ℂ _ q (2 • orderOf q • x) →
        algebraMap Z B z = κ (.single (-x) 1) ^ orderOf q)
    -- a general point of the torus
    {𝔮 : Ideal B} [𝔮.IsPrime]
    (hF : ∀ z r, algebraMap Z (latticeSpecialization ℂ G.weightDatum q) z =
      ofRootLattice _ (deConciniKacSpecialization.negRootVector ℂ G.cartan q w r) ^ orderOf q →
        algebraMap Z B z ∈ 𝔮)
    (h𝔮 : ∀ x ≠ 0, Transcendental ℂ (Ideal.Quotient.mk 𝔮 (κ (.single x 1)))) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module B V) (_ : Module ℂ V) (_ : IsScalarTower ℂ B V)
      (π : latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] End B V) (c : Multiplicative Λ →* B)
      (v : V) (b : Basis (Fin w.length → Fin (orderOf q)) B V),
      (∀ i, π (latticeSpecialization.E ℂ _ q i) v = 0) ∧
      (∀ x, π (latticeSpecialization.K ℂ _ q x) v = c (ofAdd x) • v) ∧
      (∀ x, ∃ z, algebraMap Z (latticeSpecialization ℂ G.weightDatum q) z =
        latticeSpecialization.K ℂ _ q (orderOf q • x) ∧ algebraMap Z B z =
          c (ofAdd x) ^ orderOf q) ∧
      (∀ x, c (ofAdd (-(2 • x))) = algebraMap ℂ B (q ^ G.twoRhoCoweight x : ℂˣ) *
        κ (.single x 1)) ∧
      (∀ x ≠ 0, Transcendental ℂ (c (ofAdd x))) ∧
      (∀ a, b a = π (monomial _ G.isFiniteType hg hw (fun r => a r, 0, 0)) v) ∧
      (∀ a, π (algebraMap A _ a) = algebraMap B (End B V) (algebraMap A B a)) ∧
      (∀ r, ∃ s ∈ 𝔮, π (ofRootLattice _ (deConciniKacSpecialization.negRootVector ℂ G.cartan q w r ^
        orderOf q)) v = s • v) ∧
      ∀ {ι : Type} (t : Finset ι) (s : ι → B) (u : ι → latticeSpecialization ℂ G.weightDatum q),
        ∑ i ∈ t, s i • π (u i) = 0 → ∃ r : B, r ≠ 0 ∧ r • ∑ i ∈ t, s i ⊗ₜ[A] u i = 0 := by
  have hζ : IsPrimitiveRoot (q : ℂ) (orderOf q) :=
    IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf q)
  obtain ⟨V, i1, i2, i3, i4, π, c, v, b, hπE, hπK, hc, hc', hb, hπ, hπV⟩ :=
    hP.exists_highestVector hq.1.one_lt hq.1.odd hq.1.coprime hζ hg hw hZ hZ'
      (χ := IsScalarTower.toAlgHom ℂ Z B) hE hK G.twoRhoCoweight
  have hspan : Submodule.span B (Set.range fun u => π u v) = ⊤ := by
    refine top_le_iff.mp (b.span_eq ▸ Submodule.span_mono ?_)
    rintro _ ⟨a, rfl⟩
    exact ⟨_, (hb a).symm⟩
  have hπh f : π (h f) v = κ f • v :=
    LinearMap.congr_fun (linearMap_ext_repCharacter q
      (F := { toFun f := π (h f) v, map_add' f f' := by simp, map_smul' a f := by simp })
      (F' := (κ.comp (torusInvariants ℂ _).val).toLinearMap.smulRight v) fun V =>
        (congrArg (π · v) (hh V)).trans (hπV V)) f
  have hπA a : π (algebraMap A _ a) = algebraMap B (End B V) (algebraMap A B a) := by
    have ha : a ∈ Algebra.adjoin Z (Set.range a') := hA ▸ trivial
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨f, rfl⟩ := ha
      exact apply_eq_algebraMap hspan (Algebra.commutes _) (by rw [(ha' f).1, hπh, (ha' f).2])
    | algebraMap z =>
      rw [← IsScalarTower.algebraMap_apply Z A (latticeSpecialization ℂ G.weightDatum q), hπ,
        ← IsScalarTower.algebraMap_apply Z A B]
      rfl
    | add a a' _ _ h h' => simp only [map_add, h, h']
    | mul a a' _ _ h h' => simp only [map_mul, h, h']
  have hcT x (hx : x ≠ 0) : Transcendental ℂ (Ideal.Quotient.mk 𝔮 (c (ofAdd x))) := by
    intro h1
    refine h𝔮 (-x) (neg_ne_zero.2 hx) ?_
    have h2 := hc' (-x)
    rw [smul_neg, neg_neg, ofAdd_nsmul, map_pow, ← Algebra.smul_def, ← inv_smul_eq_iff₀
      (Units.ne_zero _)] at h2
    rw [← h2]
    exact (h1.pow 2).smul _
  have : NeZero (orderOf q) := ⟨by have := hq.1.one_lt; omega⟩
  have hR := injective_rootSum_weightDatum G
  obtain ⟨b₀, hb₀⟩ := latticeSpecialization.exists_basis_monomial (R := G.weightDatum)
    G.isFiniteType hg hw hR
  have H := latticeSpecialization.isCentralLattice_monomial G.isFiniteType hq.1.one_lt hq.1.odd
    hq.1.coprime hζ hg hw (finBasis ℤ Λ) hR b₀ hb₀
  obtain ⟨g, -, hig, hgK, hgE, hgF⟩ := latticeSpecialization.exists_centralHom hb₀ H hZ hZ'
  refine ⟨V, i1, i2, i3, i4, π, c, v, b, hπE, hπK, fun x => ⟨_, hgK x, hc _ x (hgK x)⟩, hc', ?_, hb,
    hπA, fun r => ?_, fun t s u ht => ?_⟩
  · exact fun x hx h1 => hcT x hx (h1.algHom (Ideal.Quotient.mkₐ ℂ 𝔮))
  · obtain ⟨s, -, h1⟩ := hgF r
    refine ⟨_, hF _ r h1, ?_⟩
    rw [map_pow, ← h1, hπ]
    rfl
  · refine hP.exists_smul_sum_tmul_eq_zero G.isFiniteType hq.1.one_lt hq.1.odd hq.1.coprime hζ hg hw
      b₀ hb₀ H ((IsScalarTower.toAlgHom ℂ Z B).comp g) ?_ (c := c) ?_ ?_ (μ := G.twoRhoCoweight) ?_
      (ξ := 𝔮) ?_ ?_ π b hπE hπK hb hπA t s u ht
    · exact fun a x b' hb' =>
        latticeSpecialization.apply_single_eq_zero (fun r => hE _ r (hgE r)) a x hb'
    · exact fun x => hc _ x (hgK x)
    · exact fun f => ⟨algebraMap Z A (g f), by rw [← IsScalarTower.algebraMap_apply, hig],
        (IsScalarTower.algebraMap_apply Z A B _).symm⟩
    · exact fun V => ⟨_, (ha' ⟨_, repCharacter_mem_torusInvariants V⟩).1.trans (hh V)⟩
    · intro r
      obtain ⟨s, hs, h1⟩ := hgF r
      have h2 : s⁻¹ • IsScalarTower.toAlgHom ℂ Z B (s • g (.single (Pi.single r 1, 0, 0) 1)) ∈ 𝔮 :=
        Submodule.smul_of_tower_mem 𝔮 _ (hF _ r h1)
      rwa [map_smul, inv_smul_smul₀ hs] at h2
    · exact hcT

/-- **The baby Verma module on a slice** of the family of flags.  An idempotent `e` that comes from
an element of rank one at the closed point maps onto it, and the kernel is torsion on the slice. -/
theorem HalfRMatrix.IsRMatrix.exists_vermaSlice (hP : P.IsRMatrix) (hw : G.cartan.IsLongestWord w)
    (hg : IsGoodValue G.cartan q)
    -- the `l`-centre
    {Z : Type} [CommRing Z] [Algebra ℂ Z] [Algebra Z (latticeSpecialization ℂ G.weightDatum q)]
    [IsScalarTower ℂ Z (latticeSpecialization ℂ G.weightDatum q)]
    (hZ : Function.Injective (algebraMap Z (latticeSpecialization ℂ G.weightDatum q)))
    (hZ' : ∀ x, x ∈ (algebraMap Z (latticeSpecialization ℂ G.weightDatum q)).range ↔
      x ∈ Submodule.span ℂ (Set.range fun p =>
        monomial G.weightDatum G.isFiniteType hg hw (orderOf q • p)))
    -- the Harish-Chandra centre
    {h : torusInvariants ℂ (Subgroup.closure (Set.range (rootDatum G).reflection)) →ₐ[ℂ]
      latticeSpecialization ℂ G.weightDatum q}
    (hh : ∀ V, h ⟨repCharacter V, repCharacter_mem_torusInvariants V⟩ =
      entriesOf (P.matrix V) (quantumTrace G.twoRhoCoweight V))
    -- the centre `A`, and a local ring `O` over the functions `H` on the family of flags
    {A H O : Type} [CommRing A] [CommRing H] [CommRing O] [IsLocalRing O] [Algebra Z A]
    [Algebra A (latticeSpecialization ℂ G.weightDatum q)]
    [IsScalarTower Z A (latticeSpecialization ℂ G.weightDatum q)] [Algebra A H] [Algebra H O]
    [Algebra A O] [IsScalarTower A H O] [Algebra Z O] [IsScalarTower Z A O] [Algebra ℂ O]
    [IsScalarTower ℂ Z O] {κ : AddMonoidAlgebra ℂ Λ →ₐ[ℂ] O}
    {a' : torusInvariants ℂ (Subgroup.closure (Set.range (rootDatum G).reflection)) → A}
    (ha' : ∀ f, algebraMap A (latticeSpecialization ℂ G.weightDatum q) (a' f) = h f ∧
      algebraMap A O (a' f) = κ f)
    (hA : Algebra.adjoin Z (Set.range a') = ⊤)
    -- the slice
    {J : Ideal O} [J.IsPrime]
    (hE : ∀ z r, algebraMap Z (latticeSpecialization ℂ G.weightDatum q) z =
      ofRootLattice _ (deConciniKacSpecialization.posRootVector ℂ G.cartan q w r) ^ orderOf q →
        Ideal.Quotient.mk J (algebraMap Z O z) = 0)
    (hK : ∀ z x, algebraMap Z (latticeSpecialization ℂ G.weightDatum q) z =
      latticeSpecialization.K ℂ _ q (2 • orderOf q • x) →
        Ideal.Quotient.mk J (algebraMap Z O z) =
          Ideal.Quotient.mk J (κ (.single (-x) 1)) ^ orderOf q)
    -- the general point of the torus
    {𝔮 : Ideal (O ⧸ J)} [𝔮.IsPrime]
    (hF : ∀ z r, algebraMap Z (latticeSpecialization ℂ G.weightDatum q) z =
      ofRootLattice _ (deConciniKacSpecialization.negRootVector ℂ G.cartan q w r) ^ orderOf q →
        Ideal.Quotient.mk J (algebraMap Z O z) ∈ 𝔮)
    (h𝔮 : ∀ x ≠ 0, Transcendental ℂ
      (Ideal.Quotient.mk 𝔮 (Ideal.Quotient.mk J (κ (.single x 1)))))
    -- the closed point
    {c₀ : Multiplicative Λ →* ℂˣ}
    (hκ₀ : ∀ x, κ (.single x 1) - algebraMap ℂ O (q ^ (-G.twoRhoCoweight x) *
      c₀ (ofAdd (-(2 • x))) : ℂˣ) ∈ maximalIdeal O)
    (hK₀ : ∀ z x, algebraMap Z (latticeSpecialization ℂ G.weightDatum q) z =
      latticeSpecialization.K ℂ _ q (orderOf q • x) →
        algebraMap Z O z - algebraMap ℂ O (c₀ (ofAdd x) ^ orderOf q : ℂˣ) ∈ maximalIdeal O)
    -- the idempotent
    {x : latticeSpecialization ℂ G.weightDatum q}
    (hx : latticeSpecialization.HasRankOne.{0} w (orderOf q) c₀ x) {g : H[X]}
    (hg0 : algebraMap H O (g.eval 0) ∈ maximalIdeal O)
    (hg1 : algebraMap H O (g.eval 1) - 1 ∈ maximalIdeal O)
    {e : H ⊗[A] latticeSpecialization ℂ G.weightDatum q} (he : e = aeval (1 ⊗ₜ x) g)
    (he' : IsIdempotentElem e) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (O ⧸ J) V) (_ : Module O V)
      (_ : IsScalarTower O (O ⧸ J) V) (_ : Module ℂ V) (_ : IsScalarTower ℂ (O ⧸ J) V)
      (_ : Module H V) (_ : IsScalarTower H O V)
      (_ : Module (H ⊗[A] latticeSpecialization ℂ G.weightDatum q) V)
      (_ : IsScalarTower H (H ⊗[A] latticeSpecialization ℂ G.weightDatum q) V)
      (_ : SMulCommClass O (H ⊗[A] latticeSpecialization ℂ G.weightDatum q) V)
      (π : latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] End (O ⧸ J) V)
      (c : Multiplicative Λ →* O ⧸ J) (v : V)
      (b : Basis (Fin w.length → Fin (orderOf q)) (O ⧸ J) V)
      (ε : (Ideal.span {e} : Ideal (H ⊗[A] latticeSpecialization ℂ G.weightDatum q))
        →ₗ[H ⊗[A] latticeSpecialization ℂ G.weightDatum q] V),
      (∀ u z, (1 ⊗ₜ u : H ⊗[A] latticeSpecialization ℂ G.weightDatum q) • z = π u z) ∧
      -- the highest vector
      (∀ i, π (latticeSpecialization.E ℂ _ q i) v = 0) ∧
      (∀ x, π (latticeSpecialization.K ℂ _ q x) v = c (ofAdd x) • v) ∧
      (∀ x, c (ofAdd (-(2 • x))) = Ideal.Quotient.mk J
        (algebraMap ℂ O (q ^ G.twoRhoCoweight x : ℂˣ) * κ (.single x 1))) ∧
      (∀ x ≠ 0, Transcendental ℂ (c (ofAdd x))) ∧
      (∀ a, b a = π (monomial _ G.isFiniteType hg hw (fun r => a r, 0, 0)) v) ∧
      -- the presentation
      Submodule.span O (Set.range ε) = ⊤ ∧
      ∀ m : O ⊗[H] (Ideal.span {e} : Ideal (H ⊗[A] latticeSpecialization ℂ G.weightDatum q)),
        AlgebraTensorModule.lift ((LinearMap.lsmul O ((Ideal.span {e} : Ideal
          (H ⊗[A] latticeSpecialization ℂ G.weightDatum q)) →ₗ[H] V)).flip
            (ε.restrictScalars H)) m = 0 →
          ∃ s ∉ J, s • m ∈ J • (⊤ : Submodule O (O ⊗[H] (Ideal.span {e} : Ideal
            (H ⊗[A] latticeSpecialization ℂ G.weightDatum q)))) := by
  obtain ⟨V, i1, i2, i3, i4, π, c, v, b, hπE, hπK, hc, hc', hcT, hb, hπA, hπF, hf⟩ :=
    hP.exists_vermaAction hw hg hZ hZ' hh (B := O ⧸ J) (κ := (Ideal.Quotient.mkₐ ℂ J).comp κ)
      (a' := a') (fun f => ⟨(ha' f).1, congrArg (Ideal.Quotient.mk J) (ha' f).2⟩) hA hE hK hF h𝔮
  let i5 : Module O V := Module.compHom V (Ideal.Quotient.mk J)
  have i6 : IsScalarTower O (O ⧸ J) V := .of_algebraMap_smul fun _ _ => rfl
  let i7 : Module H V := Module.compHom V (algebraMap H O)
  have i8 : IsScalarTower H O V := .of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower H (O ⧸ J) V := .of_algebraMap_smul fun _ _ => rfl
  obtain ⟨i9, i10, i11, hD⟩ := exists_module_tensorProduct (S := A) (H := H) (B := O ⧸ J)
    (π : latticeSpecialization ℂ G.weightDatum q →+* End (O ⧸ J) V) fun a z => by
      refine (LinearMap.congr_fun (hπA a) z).trans ?_
      change _ = Ideal.Quotient.mk J (algebraMap H O (algebraMap A H a)) • z
      rw [← IsScalarTower.algebraMap_apply A H O]
      rfl
  have hπ u z : (1 ⊗ₜ u : H ⊗[A] latticeSpecialization ℂ G.weightDatum q) • z = π u z :=
    (hD 1 u z).trans (one_smul H _)
  have i12 : SMulCommClass O (H ⊗[A] latticeSpecialization ℂ G.weightDatum q) V :=
    ⟨fun o d z => smul_comm (Ideal.Quotient.mk J o) d z⟩
  have i13 : IsScalarTower ℂ O V := .of_algebraMap_smul fun a z =>
    algebraMap_smul (O ⧸ J) a z
  have : Module.Finite (O ⧸ J) V := .of_basis b
  have : Module.Finite O V := .trans (O ⧸ J) V
  have hspan : Submodule.span O (Set.range fun u => π (ofRootLattice _ u) v) = ⊤ := by
    have h1 := congrArg (Submodule.restrictScalars O) b.span_eq
    rw [Submodule.restrictScalars_span O (O ⧸ J) Ideal.Quotient.mk_surjective,
      Submodule.restrictScalars_top] at h1
    refine top_le_iff.mp (h1 ▸ Submodule.span_mono ?_)
    rintro _ ⟨a, rfl⟩
    refine ⟨specMonomial G.isFiniteType hg hw (fun r => a r, 0, 0), ?_⟩
    dsimp only
    rw [hb, latticeSpecialization.ofRootLattice_specMonomial, map_zero]
  -- the closed point
  let ρ := Ideal.Quotient.factor (le_maximalIdeal (Ideal.IsPrime.ne_top ‹J.IsPrime›))
  have hρ s (z : V) (hs : ρ s = 0) : s • z ∈ maximalIdeal O • (⊤ : Submodule O V) := by
    obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective s
    exact Submodule.smul_mem_smul (Ideal.Quotient.eq_zero_iff_mem.1 hs) trivial
  have hc₀ : (ρ : O ⧸ J →* O ⧸ maximalIdeal O).comp c =
      ((algebraMap ℂ (O ⧸ maximalIdeal O) : ℂ →* O ⧸ maximalIdeal O).comp (Units.coeHom ℂ)).comp
        c₀ := by
    refine monoidHom_eq hq.1.odd (fun y => ?_) fun y => ?_
    · change ρ (c _) = algebraMap ℂ (O ⧸ maximalIdeal O) (c₀ _ : ℂ)
      have h1 : Ideal.Quotient.mk _ (κ (.single y 1)) = _ := Ideal.Quotient.eq.2 (hκ₀ y)
      rw [hc' y, map_mul]
      change algebraMap ℂ (O ⧸ maximalIdeal O) _ * Ideal.Quotient.mk _ (κ (.single y 1)) = _
      rw [h1]
      change algebraMap ℂ (O ⧸ maximalIdeal O) _ * algebraMap ℂ (O ⧸ maximalIdeal O) _ = _
      rw [← map_mul, ← Units.val_mul, ← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
    · change ρ (c _) ^ _ = algebraMap ℂ (O ⧸ maximalIdeal O) (c₀ _ : ℂ) ^ _
      obtain ⟨z, hz, hz'⟩ := hc y
      have h1 : Ideal.Quotient.mk _ (algebraMap Z O z) = _ := Ideal.Quotient.eq.2 (hK₀ z y hz)
      rw [← map_pow, ← hz']
      refine h1.trans ?_
      rw [Units.val_pow_eq_pow_val, map_pow, map_pow]
      rfl
  let σ : latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] End O V :=
    { toFun u := (π u).restrictScalars O
      map_one' := by rw [map_one]; rfl
      map_mul' u u' := by rw [map_mul]; rfl
      map_zero' := by rw [map_zero]; rfl
      map_add' u u' := by rw [map_add]; rfl
      commutes' a := by rw [AlgHom.commutes]; rfl }
  have hK' y : σ (latticeSpecialization.K ℂ _ q y) v - (c₀ (ofAdd y) : ℂ) • v ∈
      maximalIdeal O • (⊤ : Submodule O V) := by
    change π _ v - _ ∈ _
    rw [hπK, ← algebraMap_smul (O ⧸ J) (c₀ (ofAdd y) : ℂ), ← sub_smul]
    refine hρ _ _ ?_
    rw [map_sub, sub_eq_zero]
    exact DFunLike.congr_fun hc₀ _
  have hF' r : σ (ofRootLattice _ (deConciniKacSpecialization.negRootVector ℂ G.cartan q w r ^
      orderOf q)) v ∈ maximalIdeal O • (⊤ : Submodule O V) := by
    obtain ⟨s, hs, h1⟩ := hπF r
    obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective s
    change π _ v ∈ _
    rw [h1]
    refine hρ _ _ (Ideal.Quotient.eq_zero_iff_mem.2 (of_not_not fun h2 => ?_))
    exact Ideal.IsPrime.ne_top' (𝔮.eq_top_of_isUnit_mem hs ((notMem_maximalIdeal.1 h2).map _))
  have h1 := hx σ v (fun i => (hπE i).symm ▸ zero_mem _) hK' hF' hspan
  obtain ⟨h2, h3⟩ := aeval_apply_sub_mem h1.1 h1.2 (g := g.map (algebraMap H O))
    (by rwa [eval_zero_map]) (by rwa [eval_one_map])
  have h4 z : e • z = aeval (σ x) (g.map (algebraMap H O)) z := by
    rw [he]
    exact aeval_smul_eq (T := σ x) (hπ x) g z
  obtain ⟨ε, hε, hε'⟩ := exists_hom_of_isIdempotentElem (O := O) (H := H) (I := J) he' (v := v)
    (top_le_iff.mp (hspan ▸ Submodule.span_mono (by
      rintro _ ⟨u, rfl⟩
      exact ⟨1 ⊗ₜ ofRootLattice _ u, hπ _ v⟩)))
    (by rwa [h4]) (fun z => by simpa only [h4] using h3 z)
    (exists_smul_mem_smul_top hπ fun t ht => hf t _ _ ht)
  exact ⟨V, i1, i2, i5, i6, i3, i4, i7, i8, i9, i10, i12, π, c, v, b, ε, hπ, hπE, hπK, hc', hcT, hb,
    hε, hε'⟩

end StatementNotions.GenusOne
