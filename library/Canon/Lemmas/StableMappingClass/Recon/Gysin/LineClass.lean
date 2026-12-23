/-
The classes of the coordinates of a torus quotient.
-/
import Canon.Lemmas.StableMappingClass.Recon.Gysin.TorusQuotient

/-!
# The classes of the coordinates of a torus quotient

The classes of the coordinates of the homotopy quotient come from unique classes of the base, the
first Chern classes of the line orbibundles of the coordinates.  They are natural, for one
coordinate they span the classes of degree two that vanish on the total space when
the base has only the scalars in degree zero, and with classes whose pull-backs generate the
cohomology of the total space freely up to a degree they generate that of the base.

## Main definitions

* `StableMappingClass.Recon.IsTorusQuotient.lineClass`.

## Main results

* `StableMappingClass.Recon.IsTorusQuotient.isFreelyGeneratedAt_sum_lineClass`.
* `StableMappingClass.Recon.IsTorusQuotient.map_lineClass`,
  `StableMappingClass.Recon.IsTorusQuotient.exists_eq_smul_lineClass`.
-/

open Set Topology AlgebraicTopology

noncomputable section

namespace StableMappingClass.Recon

attribute [local instance] nonzeroSeqAction

variable {ι : Type}

instance : ContractibleSpace (ι → NonzeroSeq) := by
  obtain ⟨e, ⟨K⟩⟩ := (contractible_iff_id_nullhomotopic NonzeroSeq).1 inferInstance
  exact (contractible_iff_id_nullhomotopic _).2 ⟨fun _ => e, ⟨
    { toFun := fun a i => K (a.1, a.2 i)
      continuous_toFun := continuous_pi fun i => K.continuous.comp
        (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
      map_zero_left := fun x => funext fun i => K.map_zero_left (x i)
      map_one_left := fun x => funext fun i => K.map_one_left (x i) }⟩⟩

/-- The projection from the product with the families of sequences is bijective in cohomology. -/
theorem bijective_map_fst {P : Type} [TopologicalSpace P] (R : Type) [CommRing R] (n : ℕ) :
    Function.Bijective (singularCohomologyB.map R R n (prodProjFst P (ι → NonzeroSeq))) := by
  refine ⟨fun a b h => ?_, fun a =>
    ⟨_, singularCohomologyB.eq_map_fst_of_contractible (fun _ => NonzeroSeq.basic) n a⟩⟩
  have h' := congrArg (singularCohomologyB.map R R n
    (prodSection P (fun _ : ι => NonzeroSeq.basic))) h
  rwa [singularCohomologyB.map_map, singularCohomologyB.map_map,
    show (prodProjFst P (ι → NonzeroSeq)).comp (prodSection P fun _ => NonzeroSeq.basic) =
      ContinuousMap.id P from ContinuousMap.ext fun _ => rfl, singularCohomologyB.map_id] at h'

variable {P X : Type} [TopologicalSpace P] [TopologicalSpace X] [MulAction (ι → ℂˣ) P]
  [ContinuousSMul (ι → ℂˣ) P] [Fintype ι]

namespace IsTorusQuotient

variable {p : C(P, X)} (hp : IsTorusQuotient (ι := ι) p)

/-- **The class of a coordinate on the base.** -/
def lineClass (i : ι) : singularCohomologyB ℂ X ℂ 2 :=
  (LinearEquiv.ofBijective _ (hp.bijective_map_proj 2)).symm (coordinateClass ι P ℂ i)

/-- The class of a coordinate pulls back to that of the homotopy quotient. -/
theorem map_proj_lineClass (i : ι) :
    singularCohomologyB.map ℂ ℂ 2 hp.proj (hp.lineClass i) = coordinateClass ι P ℂ i :=
  (LinearEquiv.ofBijective _ (hp.bijective_map_proj 2)).apply_symm_apply _

omit [ContinuousSMul (ι → ℂˣ) P] [Fintype ι] in
/-- Pulling back from the base to the product. -/
theorem map_toHomotopyQuotient_map_proj {n : ℕ} (a : singularCohomologyB ℂ X ℂ n) :
    singularCohomologyB.map ℂ ℂ n toHomotopyQuotient (singularCohomologyB.map ℂ ℂ n hp.proj a) =
      singularCohomologyB.map ℂ ℂ n (prodProjFst P (ι → NonzeroSeq))
        (singularCohomologyB.map ℂ ℂ n p a) := by
  rw [singularCohomologyB.map_map, singularCohomologyB.map_map]
  rfl

/-- **The Gysin sequence of the torus quotient**, in the form of free generation. -/
theorem isFreelyGeneratedAt_sum_lineClass {σ : Type} {wt : σ → ℕ} {hwt : ∀ a, Even (wt a)}
    {v : ∀ a, singularCohomologyB ℂ X ℂ (wt a)} {K : ℕ}
    (h : ∀ n ≤ K, IsFreelyGeneratedAt ℂ wt hwt
      (fun a => singularCohomologyB.map ℂ ℂ (wt a) p (v a)) n) :
    ∀ n ≤ K, IsFreelyGeneratedAt ℂ (sumWeight ι wt) (even_sumWeight (hwt := hwt) ι)
      (sumClasses v hp.lineClass) n := by
  intro n hn
  refine (isFreelyGeneratedAt_map (hp.bijective_map_proj n)).1 ?_
  have e : (fun a => singularCohomologyB.map ℂ ℂ (sumWeight ι wt a) hp.proj
      (sumClasses v hp.lineClass a)) =
      sumClasses (fun a => singularCohomologyB.map ℂ ℂ (wt a) hp.proj (v a))
        (coordinateClass ι P ℂ) := funext fun a => by
    rcases a with a | i
    · rfl
    · exact hp.map_proj_lineClass i
  rw [e]
  refine isFreelyGeneratedAt_homotopyQuotient (hwt := hwt) ℂ (fun m hm => ?_) n hn
  have e' : (fun a => singularCohomologyB.map ℂ ℂ (wt a) toHomotopyQuotient
      (singularCohomologyB.map ℂ ℂ (wt a) hp.proj (v a))) =
      fun a => singularCohomologyB.map ℂ ℂ (wt a) (prodProjFst P (ι → NonzeroSeq))
        (singularCohomologyB.map ℂ ℂ (wt a) p (v a)) :=
    funext fun a => hp.map_toHomotopyQuotient_map_proj (v a)
  rw [e']
  exact (isFreelyGeneratedAt_map (bijective_map_fst ℂ m)).2 (h m hm)


/-- **Naturality of the classes of the coordinates.** -/
theorem map_lineClass {ι' P' X' : Type} [TopologicalSpace P'] [TopologicalSpace X']
    [MulAction (ι' → ℂˣ) P'] [ContinuousSMul (ι' → ℂˣ) P'] [Fintype ι'] {p' : C(P', X')}
    (hp' : IsTorusQuotient (ι := ι') p') (f : ι' → ι) (g : C(P, P'))
    (hg : ∀ (t : ι → ℂˣ) x, g (t • x) = (fun j => t (f j)) • g x) (φ : C(X, X'))
    (hφ : ∀ a, φ (p a) = p' (g a)) (j : ι') :
    singularCohomologyB.map ℂ ℂ 2 φ (hp'.lineClass j) = hp.lineClass (f j) := by
  refine (hp.bijective_map_proj 2).1 ?_
  rw [hp.map_proj_lineClass, ← map_coordinateClass ℂ f g hg, ← hp'.map_proj_lineClass,
    singularCohomologyB.map_map, singularCohomologyB.map_map]
  refine congrArg (fun F => singularCohomologyB.map ℂ ℂ 2 F (hp'.lineClass j))
    (ContinuousMap.ext fun u => ?_)
  obtain ⟨a, rfl⟩ := Quotient.mk_surjective u
  exact hφ a.1

/-- **The class of the only coordinate spans the classes that vanish on the total space**, when
the base has only scalars in degree zero. -/
theorem exists_eq_smul_lineClass [Unique ι]
    (hone : ∀ a : singularCohomologyB ℂ X ℂ 0, ∃ c : ℂ, a = c • GradedMonoid.GOne.one)
    {ψ : singularCohomologyB ℂ X ℂ 2} (hψ : singularCohomologyB.map ℂ ℂ 2 p ψ = 0) :
    ∃ c : ℂ, ψ = c • hp.lineClass default := by
  classical
  let χ := (Pi.evalMonoidHom (fun _ : ι => ℂˣ) default).comp (⊤ : Subgroup (ι → ℂˣ)).subtype
  have hH : ∀ t, t ∈ torusPart (∅ : Finset ι) ↔
      ∃ ht : t ∈ (⊤ : Subgroup (ι → ℂˣ)), χ ⟨t, ht⟩ = 1 := fun t =>
    ⟨fun ht => ⟨Subgroup.mem_top t, ht _ (Finset.notMem_empty _)⟩,
      fun ⟨_, h1⟩ i _ => (congrArg t (Unique.eq_default i)).trans h1⟩
  let sec : C(ℂˣ, ι → ℂˣ) := ⟨fun z => Pi.mulSingle (M := fun _ : ι => ℂˣ) default z,
    continuous_mulSingle (A := fun _ : ι => ℂˣ) default⟩
  obtain ⟨-, hker, -⟩ := (coordinateFrame (P := P) (⊤ : Subgroup (ι → ℂˣ)) default).gysin hH sec
    (fun z => Subgroup.mem_top _)
    (fun z => Pi.mulSingle_eq_same (M := fun _ : ι => ℂˣ) default z) ℂ
  let q := toOrbitSpace (Q := P × (ι → NonzeroSeq)) (torusPart (∅ : Finset ι))
  have hq : Function.Bijective q := ⟨fun x y hxy => by
    obtain ⟨k, rfl⟩ := toOrbitSpace_eq_iff.1 hxy
    rw [Subgroup.smul_def, show k.1 = 1 from funext fun i => k.2 i (Finset.notMem_empty i),
      one_smul], Quotient.mk_surjective⟩
  let e := (Equiv.ofBijective q hq).toHomeomorphOfContinuousOpen q.continuous
    (isOpenQuotientMap_toOrbitSpace _).isOpenMap
  have h0 : singularCohomologyB.map ℂ ℂ 2
      (orbitSpaceMap (Q := P × (ι → NonzeroSeq)) (CharacterFrame.kernel_le hH))
      (singularCohomologyB.map ℂ ℂ 2 hp.proj ψ) = 0 := by
    refine (singularCohomologyB.bijective_map_of_homotopyEquiv (R := ℂ) (A := ℂ)
      e.toHomotopyEquiv q rfl 2).1 ?_
    rw [map_zero, singularCohomologyB.map_map, singularCohomologyB.map_map,
      show hp.proj.comp ((orbitSpaceMap (CharacterFrame.kernel_le hH)).comp q) =
        p.comp (prodProjFst P (ι → NonzeroSeq)) from rfl,
      ← singularCohomologyB.map_map, hψ, map_zero]
  obtain ⟨a, ha⟩ := (hker 0 _).1 h0
  obtain ⟨a', rfl⟩ := (hp.bijective_map_proj 0).2 a
  obtain ⟨c, rfl⟩ := hone a'
  refine ⟨c, (hp.bijective_map_proj 2).1 (DirectSum.of_injective
    (β := fun k => singularCohomologyB ℂ (HomotopyQuotient ι P) ℂ k) 2 ?_)⟩
  have h1 : DirectSum.of (fun k => singularCohomologyB ℂ (HomotopyQuotient ι P) ℂ k) 0
      (singularCohomologyB.map ℂ ℂ 0 hp.proj GradedMonoid.GOne.one) = 1 := by
    rw [← singularCohomologyRingMap_of]
    exact map_one _
  rw [map_smul, hp.map_proj_lineClass, ← ha]
  refine (DirectSum.of_mul_of (A := fun k => singularCohomologyB ℂ (HomotopyQuotient ι P) ℂ k)
    (singularCohomologyB.map ℂ ℂ 0 hp.proj (c • GradedMonoid.GOne.one))
    (coordinateClass ι P ℂ default)).symm.trans ?_
  rw [map_smul, DirectSum.of_smul, h1, smul_one_mul, ← DirectSum.of_smul]

end IsTorusQuotient

end StableMappingClass.Recon
