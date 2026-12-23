/-
Pull-backs of irreducible representations are reductions of Weyl modules over any ring.
-/
import Canon.Lemmas.FloerLinks.Webster.IntegralWeylModule
import Canon.Lemmas.FloerLinks.Webster.WeightBasis
import Canon.Lemmas.StatementNotions.AzumayaFibre.FormLattice
import Canon.Lemmas.StatementNotions.SmallHopf.RootWeight
import Canon.Lemmas.Tilting.General.LowestWeight

/-!
# Reductions of Weyl modules

An object of `Rep_q(G)` with a highest vector is the target of a semilinear map from the Weyl module
of its weight over any ring `S` with a map to `ℂ` that takes the parameter to `q`: the lattice of
Weyl modules over `ℤ[q, q⁻¹]` has generators and relations that hold for the highest vector.  For
the pull-back of an irreducible representation this map is onto, so it is a reduction.

## Main results

* `StatementNotions.AzumayaFibre.exists_weylMap`: the map.
* `StatementNotions.AzumayaFibre.exists_isReduction`
-/

open QuantumGroup FloerLinks.Webster ReductiveDatum
open QuantumGroup.IntegrableModule (RootForm)
open ChainFactorization.IsFrobeniusMap (pullFree)

noncomputable section

namespace StatementNotions.AzumayaFibre

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- The parameter over a ring and over `ℂ`. -/
theorem map_specializationHom {S : Type} [CommRing S] {ε : S →+* ℂ} {v : Sˣ}
    (hv : Units.map (ε : S →* ℂ) v = q) (c : laurentSubalgebra ℤ ℚ) :
    ε (RestrictedUq.specializationHom S v c) = RestrictedUq.specializationHom ℂ q c := by
  rw [← hv, ← RestrictedUq.comp_specializationHom]
  rfl

/-- The action of the quantum group of the root lattice. -/
abbrev rootRep (F : LusztigRep G ℂ q) :
    RestrictedUq (RootDatum.rootLattice G.cartan) ℂ q →ₐ[ℂ] Module.End ℂ F.V :=
  F.ρ.comp (RestrictedUq.ofRootLattice G.latticeDatum ℂ q)

variable {F : LusztigRep G ℂ q} {x : Λ} {u : F.V}

/-- The weight of a highest vector is dominant, and what kills the generator of the simple module of
this weight kills the highest vector. -/
theorem exists_dominant [Module.Finite ℂ F.V] (hu : u ∈ F.weight x) (hu0 : u ≠ 0)
    (hE : ∀ i (r : ℕ), r ≠ 0 → F.ρ (RestrictedUq.E G.latticeDatum ℂ q i r) u = 0) :
    ∃ n : I → ℕ, (∀ i, G.coroot i x = n i) ∧
    ∀ z : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice G.cartan),
      (z : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice G.cartan)) •
        RootForm.vector G.cartan n = 0 →
      rootRep F (RestrictedUq.ofLusztigForm (RootDatum.rootLattice G.cartan) ℂ q z) u = 0 := by
  have hE' : ∀ i (r : ℕ), r ≠ 0 →
      rootRep F (RestrictedUq.E (RootDatum.rootLattice G.cartan) ℂ q i r) u = 0 := fun i r hr =>
    (congrArg (F.ρ · u) (RestrictedUq.ofRootLattice_E ..)).trans (hE i r hr)
  have hu' : u ∈ RestrictedUq.weightSpace (rootRep F) fun i => G.coroot i x :=
    SmallHopf.weight_le_weightSpace F x hu
  obtain ⟨n, hn⟩ : ∃ n : I → ℕ, (fun i => G.coroot i x) = fun i => (n i : ℤ) :=
    ⟨_, funext fun i => (Int.toNat_of_nonneg ((Tilting.isDominant_and_exists_isRepHom_weylModule
      G.cartan q G.isFiniteType hu' hu0 hE').1 i)).symm⟩
  rw [hn] at hu'
  obtain ⟨-, f, hf, hfu⟩ := Tilting.isDominant_and_exists_isRepHom_weylModule G.cartan q
    G.isFiniteType hu' hu0 hE'
  refine ⟨n, congrFun hn, fun z hz => ?_⟩
  obtain ⟨e, he⟩ := Tilting.exists_equiv_simpleModule_vector G.cartan n G.isFiniteType
  have h := Tilting.WeylModule.action_ofLusztigForm_highestWeightVector_eq_zero G.cartan ℂ q
    (x := fun i => (n i : ℤ)) (u := z) (by rw [← he, ← map_smul, hz, map_zero])
  rw [← hfu, ← hf.apply]
  exact (congrArg f h).trans (map_zero f)

/-- A semilinear map of the coordinates of a Weyl module. -/
theorem exists_semilinear {n : I → ℕ}
    (hker : ∀ z : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice G.cartan),
      (z : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice G.cartan)) •
        RootForm.vector G.cartan n = 0 →
      rootRep F (RestrictedUq.ofLusztigForm (RootDatum.rootLattice G.cartan) ℂ q z) u = 0)
    {N : ℕ} (e : Module.Basis (Fin N) (RatFunc ℚ) (RootForm G.cartan n))
    (hspan : Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range e) =
      RootForm.integralForm G.cartan n)
    {S : Type} [CommRing S] {ε : S →+* ℂ} {v : Sˣ} (hv : Units.map (ε : S →* ℂ) v = q) :
    ∃ p : (Fin N → S) →ₛₗ[ε] F.V, ∀ z : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice G.cartan),
      p (specVec G n e S v
        ((z : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice G.cartan)) •
          RootForm.vector G.cartan n)) =
      rootRep F (RestrictedUq.ofLusztigForm (RootDatum.rootLattice G.cartan) ℂ q z) u := by
  let R := RootDatum.rootLattice G.cartan
  have hz : ∀ s, ∃ z : Uq.lusztigForm ℤ ℚ R,
      (z : Uq (RatFunc ℚ) (genericParameter ℚ) R) • RootForm.vector G.cartan n = e s := fun s => by
    have h := basis_mem_integralForm G n e hspan s
    rw [← SetLike.mem_coe, ← Tilting.coe_span_lusztigForm_vector] at h
    exact Submodule.mem_span_singleton.1 h
  choose z hz using hz
  let w : Fin N → F.V := fun s => rootRep F (RestrictedUq.ofLusztigForm R ℂ q (z s)) u
  refine ⟨{
    toFun := fun y => ∑ s, ε (y s) • w s
    map_add' := fun y y' => by simp only [Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib]
    map_smul' := fun a y => by
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_smul, Finset.smul_sum] }, fun t => ?_⟩
  have ht : (t : Uq (RatFunc ℚ) (genericParameter ℚ) R) • RootForm.vector G.cartan n ∈
      RootForm.integralForm G.cartan n := by
    rw [← SetLike.mem_coe, ← Tilting.coe_span_lusztigForm_vector]
    exact Submodule.mem_span_singleton.2 ⟨t, rfl⟩
  let c : Fin N → laurentSubalgebra ℤ ℚ := fun s =>
    ⟨e.repr ((t : Uq (RatFunc ℚ) (genericParameter ℚ) R) • RootForm.vector G.cartan n) s,
      repr_mem_of_mem_span e (hspan ▸ ht) s⟩
  have h₁ : ∀ s, ε (specVec G n e S v
      ((t : Uq (RatFunc ℚ) (genericParameter ℚ) R) • RootForm.vector G.cartan n) s) =
        RestrictedUq.specializationHom ℂ q (c s) := fun s => by
    rw [specVec_apply G n e S v (c := c s) rfl, map_specializationHom hv]
  have h₂ := hker (t - ∑ s, c s • z s) (by
    rw [AddSubgroupClass.coe_sub, sub_smul, AddSubmonoidClass.coe_finsetSum, Finset.sum_smul,
      sub_eq_zero, ← e.sum_repr ((t : Uq (RatFunc ℚ) (genericParameter ℚ) R) • _)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← hz s]
    exact (smul_assoc (c s : RatFunc ℚ) (z s : Uq (RatFunc ℚ) (genericParameter ℚ) R) _).symm)
  rw [map_sub, map_sub, LinearMap.sub_apply, sub_eq_zero] at h₂
  rw [h₂]
  change ∑ s, ε (specVec G n e S v
      ((t : Uq (RatFunc ℚ) (genericParameter ℚ) R) • RootForm.vector G.cartan n) s) • w s = _
  simp only [h₁, map_sum, RestrictedUq.ofLusztigForm_smul, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, w]
  rfl

/-- Weyl modules over any ring map to objects over `ℂ` with a highest vector. -/
theorem exists_weylMap (hu : u ∈ F.weight x) {n : I → ℕ} (hn : ∀ i, G.coroot i x = n i)
    (hker : ∀ z : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice G.cartan),
      (z : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice G.cartan)) •
        RootForm.vector G.cartan n = 0 →
      rootRep F (RestrictedUq.ofLusztigForm (RootDatum.rootLattice G.cartan) ℂ q z) u = 0)
    {N : ℕ} (e : Module.Basis (Fin N) (RatFunc ℚ) (RootForm G.cartan n)) (deg : Fin N → I →₀ ℕ)
    (he : ∀ s, e s ∈ RootForm.weightSpace G.cartan n (deg s))
    (hspan : Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range e) =
      RootForm.integralForm G.cartan n)
    {S : Type} [CommRing S] {ε : S →+* ℂ} {v : Sˣ} (hv : Units.map (ε : S →* ℂ) v = q) :
    ∃ p : (weylModule G n x hn e deg he hspan S v).V →ₛₗ[ε] F.V, u ∈ Set.range p ∧
      (∀ (a : Uq.lusztigForm ℤ ℚ G.latticeDatum) y,
        p ((weylModule G n x hn e deg he hspan S v).ρ
            (RestrictedUq.ofLusztigForm G.latticeDatum S v a) y) =
          F.ρ (RestrictedUq.ofLusztigForm G.latticeDatum ℂ q a) (p y)) ∧
      ∀ w, ∀ y ∈ (weylModule G n x hn e deg he hspan S v).weight w, p y ∈ F.weight w := by
  let R := RootDatum.rootLattice G.cartan
  let X := weylModule G n x hn e deg he hspan S v
  obtain ⟨p, hp⟩ := exists_semilinear hker e hspan hv
  have key : ∀ (a : Uq.lusztigForm ℤ ℚ G.latticeDatum) (a₀ : Uq.lusztigForm ℤ ℚ R),
      (∀ y, weylAction G n x hn a y = (a₀ : Uq (RatFunc ℚ) (genericParameter ℚ) R) • y) →
      rootRep F (RestrictedUq.ofLusztigForm R ℂ q a₀) =
        F.ρ (RestrictedUq.ofLusztigForm G.latticeDatum ℂ q a) →
      ∀ y : X.V, p (X.ρ (RestrictedUq.ofLusztigForm G.latticeDatum S v a) y) =
        F.ρ (RestrictedUq.ofLusztigForm G.latticeDatum ℂ q a) (p y) := by
    intro a a₀ h₁ h₂ y
    have hs : ∀ s, p (X.ρ (RestrictedUq.ofLusztigForm G.latticeDatum S v a) (Pi.single s 1)) =
        F.ρ (RestrictedUq.ofLusztigForm G.latticeDatum ℂ q a) (p (Pi.single s 1)) := fun s => by
      have h := basis_mem_integralForm G n e hspan s
      rw [← SetLike.mem_coe, ← Tilting.coe_span_lusztigForm_vector] at h
      obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.1 h
      have hz' : (z : Uq (RatFunc ℚ) (genericParameter ℚ) R) • RootForm.vector G.cartan n =
        e s := hz
      refine (congrArg p (weylRep_single G n x hn e deg he hspan S v a s)).trans ?_
      rw [h₁, ← hz', ← mul_smul]
      refine (hp (a₀ * z)).trans ?_
      rw [map_mul, map_mul, Module.End.mul_apply, h₂, ← hp z, hz', specVec_basis]
    suffices y ∈ LinearMap.eqLocus
        (p.comp (X.ρ (RestrictedUq.ofLusztigForm G.latticeDatum S v a)))
        ((F.ρ (RestrictedUq.ofLusztigForm G.latticeDatum ℂ q a)).comp p) from this
    rw [show y = _ from pi_eq_sum_univ' y]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (hs s)
  have hE' : ∀ i r (y : X.V), p (X.ρ (RestrictedUq.E G.latticeDatum S v i r) y) =
      F.ρ (RestrictedUq.E G.latticeDatum ℂ q i r) (p y) := fun i r =>
    key ⟨_, Uq.dividedPower_E_mem_lusztigForm i r⟩ ⟨_, Uq.dividedPower_E_mem_lusztigForm i r⟩
      (fun y => by
        rw [weylAction_dividedPower_E, ← RootForm.lsmul_E, ← map_dividedPower]
        rfl)
      (congrArg F.ρ (RestrictedUq.ofRootLattice_E ..))
  have hF' : ∀ i r (y : X.V), p (X.ρ (RestrictedUq.F G.latticeDatum S v i r) y) =
      F.ρ (RestrictedUq.F G.latticeDatum ℂ q i r) (p y) := fun i r =>
    key ⟨_, Uq.dividedPower_F_mem_lusztigForm i r⟩ ⟨_, Uq.dividedPower_F_mem_lusztigForm i r⟩
      (fun y => by
        rw [weylAction_dividedPower_F, ← RootForm.lsmul_F, ← map_dividedPower]
        rfl)
      (congrArg F.ρ (RestrictedUq.ofRootLattice_F ..))
  let P : Submodule S X.V := ⨆ w, X.weight w ⊓ (F.weight w).comap p
  let y₀ : X.V := specVec G n e S v (RootForm.vector G.cartan n)
  have hy₀ : y₀ ∈ X.weight x := by
    have h := specVec_mem_coordDegree G n x e deg he S v
      (IntegrableModule.vector_mem_weightSpace G.cartan n)
    rwa [Finsupp.sum_zero_index, sub_zero] at h
  have hpy₀ : p y₀ = u := by
    have h := hp 1
    rwa [OneMemClass.coe_one, one_smul, map_one, map_one, Module.End.one_apply] at h
  have hP : P = ⊤ := eq_top_iff.2 fun y _ => by
    obtain ⟨a, rfl⟩ := surjective_weylRep_specVec_vector G n x hn e deg he hspan S v y
    refine RestrictedUq.map_mem_of_generators _ _ _ X.ρ P (fun i r y hy => ?_)
      (fun i r y hy => ?_) (fun μ y hy => ?_) a (w := y₀)
      (Submodule.mem_iSup_of_mem x ⟨hy₀, show p y₀ ∈ F.weight x from hpy₀.symm ▸ hu⟩)
    · refine (iSup_le fun w y hy => Submodule.mem_iSup_of_mem (w + r • G.root i)
        ⟨X.E_mem i r w y hy.1, ?_⟩ : P ≤ P.comap (X.ρ (RestrictedUq.E _ S v i r))) hy
      exact show p _ ∈ F.weight _ from (hE' i r y).symm ▸ F.E_mem i r w _ hy.2
    · refine (iSup_le fun w y hy => Submodule.mem_iSup_of_mem (w - r • G.root i)
        ⟨X.F_mem i r w y hy.1, ?_⟩ : P ≤ P.comap (X.ρ (RestrictedUq.F _ S v i r))) hy
      exact show p _ ∈ F.weight _ from (hF' i r y).symm ▸ F.F_mem i r w _ hy.2
    · refine (iSup_le fun w y hy => Submodule.mem_iSup_of_mem w ?_ :
        P ≤ P.comap (X.ρ (RestrictedUq.K _ S v μ))) hy
      rw [X.K_apply μ w y hy.1]
      exact Submodule.smul_mem _ _ hy
  have hw : ∀ w, ∀ y ∈ X.weight w, p y ∈ F.weight w := fun w y hy => by
    have h : P ≤ (X.weight w ⊓ (F.weight w).comap p).comap (X.proj w) := iSup_le fun w' z hz => by
      rw [Submodule.mem_comap]
      by_cases h : w' = w
      · subst h
        rwa [X.proj_of_mem hz.1]
      · rw [X.proj_of_mem_of_ne hz.1 h]
        exact zero_mem _
    have h₁ := h (hP ▸ Submodule.mem_top : y ∈ P)
    rw [Submodule.mem_comap, X.proj_of_mem hy] at h₁
    exact h₁.2
  let T := fun a : Uq.lusztigForm ℤ ℚ G.latticeDatum =>
    ∀ y : X.V, p (X.ρ (RestrictedUq.ofLusztigForm G.latticeDatum S v a) y) =
      F.ρ (RestrictedUq.ofLusztigForm G.latticeDatum ℂ q a) (p y)
  have hadd : ∀ a b, T a → T b → T (a + b) := fun a b ha hb y => by
    rw [map_add, map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ← ha, ← hb]
    exact map_add p _ _
  have hmul : ∀ a b, T a → T b → T (a * b) := fun a b ha hb y => by
    rw [map_mul, map_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ha, hb]
  have hone : T 1 := fun y => by simp only [map_one, Module.End.one_apply]
  have hsmul : ∀ (c : laurentSubalgebra ℤ ℚ) a, T a → T (c • a) := fun c a ha y => by
    rw [RestrictedUq.ofLusztigForm_smul, RestrictedUq.ofLusztigForm_smul, map_smul, map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, ← ha]
    exact (map_smulₛₗ p _ _).trans (congrArg (· • _) (map_specializationHom hv c))
  refine ⟨p, ⟨y₀, hpy₀⟩, fun a => ?_, hw⟩
  obtain ⟨a, ha⟩ := a
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with (⟨i, r, rfl⟩ | ⟨i, r, rfl⟩) | ⟨μ, rfl⟩
    · exact hE' i r
    · exact hF' i r
    · intro y
      have h : ⨆ w, X.weight w ≤ LinearMap.eqLocus
          (p.comp (X.ρ (RestrictedUq.K G.latticeDatum S v μ)))
          ((F.ρ (RestrictedUq.K G.latticeDatum ℂ q μ)).comp p) := iSup_le fun w y hy => by
        change p (X.ρ _ y) = F.ρ _ (p y)
        rw [X.K_apply μ w y hy, F.K_apply μ w _ (hw w y hy)]
        refine (map_smulₛₗ p _ _).trans (congrArg (· • _) ?_)
        rw [← hv, ← map_zpow]
        rfl
      exact h (X.iSup_weight ▸ Submodule.mem_top : y ∈ _)
  | algebraMap c =>
    have h := hsmul c 1 hone
    rw [← Algebra.algebraMap_eq_smul_one] at h
    exact h
  | add a b ha' hb' ha hb => exact hadd ⟨a, ha'⟩ ⟨b, hb'⟩ ha hb
  | mul a b ha' hb' ha hb => exact hmul ⟨a, ha'⟩ ⟨b, hb'⟩ ha hb

/-- Every object of finite dimension that is not zero has a highest vector. -/
theorem exists_highestVector [Module.Finite ℂ F.V] [Nontrivial F.V] : ∃ x, ∃ u ∈ F.weight x, u ≠ 0 ∧
    ∀ i (r : ℕ), r ≠ 0 → F.ρ (RestrictedUq.E G.latticeDatum ℂ q i r) u = 0 := by
  let T : Set Λ := {x | F.weight x ≠ ⊥}
  have hT : T.Finite := WellFoundedGT.finite_ne_bot_of_iSupIndep F.iSupIndep_weight
  have hT0 : T.Nonempty := by
    by_contra h
    refine bot_ne_top (F.iSup_weight ▸ (iSup_eq_bot.2 fun x => ?_).symm : (⊥ : Submodule ℂ F.V) = ⊤)
    by_contra hx
    exact h ⟨x, hx⟩
  obtain ⟨x, hx, hmax⟩ := hT.exists_maximalFor G.twoRhoCoweight T hT0
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 hx
  refine ⟨x, u, hu, hu0, fun i n hn => ?_⟩
  by_contra h
  have h1 : 0 < n * (2 * (G.cartan.d i : ℤ)) :=
    mul_pos (by omega) (mul_pos two_pos (by exact_mod_cast G.cartan.d_pos i))
  have h2 : G.twoRhoCoweight (x + n • G.root i) = G.twoRhoCoweight x + n * (2 * G.cartan.d i) := by
    rw [map_add, map_nsmul, G.twoRhoCoweight_root, nsmul_eq_mul]
  have h3 := hmax (j := x + n • G.root i)
    ((Submodule.ne_bot_iff _).2 ⟨_, F.E_mem i n x u hu, h⟩) (by omega)
  omega

/-- The pull-back of an irreducible representation is the reduction of a Weyl module over `S`. -/
theorem exists_isReduction (hq : G.IsFrobeniusOrder q) {S : Type} [CommRing S] {e : S →+* ℂ}
    (he : Function.Surjective e) {v : Sˣ} (hv : Units.map (e : S →* ℂ) v = q)
    (L : ClassicalRep G ℂ) [Module.Finite ℂ L.V] (hL : Hopf.IsIrreducibleRep L.ρ) :
    ∃ (X : LusztigRep G S v) (p : X.V →ₛₗ[e] (pullFree hq L).obj.V), Module.Free S X.V ∧
      Module.Finite S X.V ∧ IsReduction X (pullFree hq L).obj p := by
  classical
  have : Module.Finite ℂ (pullFree hq L).obj.V := (pullFree hq L).property.1
  have : Nontrivial (pullFree hq L).obj.V := hL.1
  obtain ⟨x, u, hu, hu0, hE⟩ := exists_highestVector (F := (pullFree hq L).obj)
  obtain ⟨n, hn, hker⟩ := exists_dominant hu hu0 hE
  obtain ⟨w, hw⟩ := G.isFiniteType.exists_isLongestWord
  obtain ⟨N, b, deg, -, -, hb, hspan, -⟩ := exists_weightBasis G.cartan n G.isFiniteType hw
  obtain ⟨p, hpu, hpρ, hpw⟩ := exists_weylMap hu hn hker b deg hb hspan hv
  refine ⟨_, p, inferInstanceAs (Module.Free S (Fin N → S)),
    inferInstanceAs (Module.Finite S (Fin N → S)), ?_, hpρ, hpw⟩
  have : RingHomSurjective e := ⟨he⟩
  have hFr := isQuantumFrobenius_quantumFrobenius_of_isFrobeniusOrder hq
  let M : Submodule ℂ L.V := LinearMap.range p
  have hrho (a : Uq.lusztigForm ℤ ℚ G.latticeDatum) {z : G.envelopingAlgebra ℂ}
      (h : G.quantumFrobenius q (RestrictedUq.ofLusztigForm G.latticeDatum ℂ q a) = z) :
      ∀ w ∈ M, L.ρ z w ∈ M := by
    rintro _ ⟨y, rfl⟩
    exact ⟨_, (hpρ a y).trans (congrArg (L.ρ · (p y)) h)⟩
  refine LinearMap.range_eq_top.1 ((hL.2 M fun a w hw =>
    envelopingAlgebra.map_mem_of_generators L.ρ M (fun μ w hw => ?_)
      (fun i => hrho ⟨_, Uq.dividedPower_E_mem_lusztigForm i _⟩
        ((hFr.map_E_mul hq i 1).trans (envelopingAlgebra.E_one ..)))
      (fun i => hrho ⟨_, Uq.dividedPower_F_mem_lusztigForm i _⟩
        ((hFr.map_F_mul hq i 1).trans (envelopingAlgebra.F_one ..))) a hw).resolve_left fun h => ?_)
  · obtain ⟨y, rfl⟩ := hw
    let X := weylModule G n x hn b deg hb hspan S v
    refine (iSup_le fun w' y hy => ?_ : ⨆ w', X.weight w' ≤
      (M.comap (L.ρ (envelopingAlgebra.ι G ℂ (lieAlgebra.h G ℂ μ)))).comap p)
        (X.iSup_weight ▸ Submodule.mem_top : y ∈ _)
    have h : p y ∈ LinearMap.eqLocus (L.ρ (envelopingAlgebra.ι G ℂ (lieAlgebra.h G ℂ μ)))
        ((μ w' / orderOf q : ℂ) • LinearMap.id) :=
      IsQuantumFrobenius.pullbackWeight_induction L.ρ (hpw w' y hy) fun z hz v hv => by
        refine (envelopingAlgebra.mem_weightSpace.1 hv μ).trans (congrArg (· • v) ?_)
        rw [← hz, map_nsmul, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast,
          mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (by have := hq.one_lt; omega))]
    change L.ρ _ (p y) ∈ M
    rw [show L.ρ _ (p y) = _ from h]
    exact M.smul_mem _ ⟨y, rfl⟩
  · obtain ⟨y, hy⟩ := hpu
    exact hu0 (hy ▸ (Submodule.mem_bot ℂ).1 (h ▸ ⟨y, rfl⟩ : p y ∈ (⊥ : Submodule ℂ L.V)))

end StatementNotions.AzumayaFibre

end
