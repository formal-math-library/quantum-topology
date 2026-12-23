/-
The tower of line bundles over the orbit space of a torus acting on a product with sequences.
-/
import Canon.Lemmas.StableMappingClass.Recon.Gysin.FreeGeneration
import Canon.Lemmas.StableMappingClass.Recon.Gysin.InfiniteLine

/-!
# The cohomology of the homotopy quotient by a torus

The torus `(ℂˣ)^ι` acts on the product of a space `P` with the families of non-zero sequences.
Its orbit space carries one class of degree two for each coordinate, and one Gysin sequence for
each of them leads up to the product itself.  So classes whose pull-backs generate the cohomology
of `P` freely up to a degree generate that of the orbit space freely with these classes.

## Main definitions

* `StableMappingClass.Recon.HomotopyQuotient`, `StableMappingClass.Recon.coordinateClass`.

## Main results

* `StableMappingClass.Recon.isFreelyGeneratedAt_homotopyQuotient`.
* `StableMappingClass.Recon.map_coordinateClass`.
-/

open Set Topology AlgebraicTopology

noncomputable section

namespace StableMappingClass.Recon

attribute [local instance] nonzeroSeqAction

variable (ι : Type) (P : Type) [MulAction (ι → ℂˣ) P]

/-- The orbit space of the torus on the product with the families of non-zero sequences. -/
abbrev HomotopyQuotient : Type :=
  OrbitSpace (⊤ : Subgroup (ι → ℂˣ)) (P × (ι → NonzeroSeq))

variable [TopologicalSpace P] [ContinuousSMul (ι → ℂˣ) P] (R : Type) [CommRing R]

/-- The class of a coordinate. -/
def coordinateClass (i : ι) : singularCohomologyB R (HomotopyQuotient ι P) R 2 :=
  (coordinateFrame (P := P) (⊤ : Subgroup (ι → ℂˣ)) i).euler R

variable {ι P}

/-- The projection of a point of `P` and a family of sequences. -/
def toHomotopyQuotient : C(P × (ι → NonzeroSeq), HomotopyQuotient ι P) :=
  toOrbitSpace ⊤

/-- The part of the torus supported in a set of coordinates. -/
def torusPart (s : Finset ι) : Subgroup (ι → ℂˣ) where
  carrier := {t | ∀ i ∉ s, t i = 1}
  one_mem' _ _ := rfl
  mul_mem' ha hb i hi := by rw [Pi.mul_apply, ha i hi, hb i hi, one_mul]
  inv_mem' ha i hi := by rw [Pi.inv_apply, ha i hi, inv_one]

/-- Pulling back along a projection between orbit spaces takes coordinate classes to each
other. -/
theorem map_orbitSpaceMap_euler {H K : Subgroup (ι → ℂˣ)} (h : H ≤ K) (i : ι) :
    singularCohomologyB.map R R 2 (orbitSpaceMap (Q := P × (ι → NonzeroSeq)) h)
      ((coordinateFrame K i).euler R) = (coordinateFrame H i).euler R := by
  have e : orbitSpaceMap (Q := P × (ι → NonzeroSeq)) h =
      CharacterFrame.orbitSpaceLift (Subgroup.inclusion h) (ContinuousMap.id _)
        fun _ _ => rfl := by
    ext u
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective u
    rfl
  rw [e]
  exact CharacterFrame.map_euler (coordinateFrame K i) (coordinateFrame H i) R _ (fun _ => rfl) _ _

/-- A class of a coordinate, on the orbit space of a part of the torus. -/
def partClass (s : Finset ι) (i : ι) :
    singularCohomologyB R (OrbitSpace (torusPart s) (P × (ι → NonzeroSeq))) R 2 :=
  singularCohomologyB.map R R 2 (orbitSpaceMap le_top) (coordinateClass ι P R i)

variable {σ : Type} {wt : σ → ℕ} {hwt : ∀ a, Even (wt a)}

variable (ι wt) in
/-- The weights of classes and of coordinates. -/
abbrev sumWeight : σ ⊕ ι → ℕ :=
  Sum.elim wt fun _ => 2

variable (ι) in
include hwt in
/-- The weights of classes and coordinates are even. -/
theorem even_sumWeight : ∀ a, Even (sumWeight ι wt a)
  | Sum.inl a => hwt a
  | Sum.inr _ => even_two

/-- Classes together with one class of degree two for every coordinate. -/
def sumClasses {X : Type*} [TopologicalSpace X] {R' : Type*} [CommRing R']
    (v : ∀ a, singularCohomologyB R' X R' (wt a)) (e : ι → singularCohomologyB R' X R' 2) :
    ∀ a, singularCohomologyB R' X R' (sumWeight ι wt a)
  | Sum.inl a => v a
  | Sum.inr i => e i

variable [Fintype ι] {v : ∀ a, singularCohomologyB R (HomotopyQuotient ι P) R (wt a)} {K : ℕ}

omit [Fintype ι] in
/-- The bottom of the induction along the coordinates. -/
theorem isFreelyGeneratedAt_part_empty {n : ℕ}
    (h : IsFreelyGeneratedAt R wt hwt
      (fun a => singularCohomologyB.map R R (wt a) toHomotopyQuotient (v a)) n) :
    IsFreelyGeneratedAt R (sumWeight ↥(∅ : Finset ι) wt)
      (even_sumWeight (hwt := hwt) ↥(∅ : Finset ι))
      (sumClasses (fun a => singularCohomologyB.map R R (wt a)
        (orbitSpaceMap (H := torusPart (∅ : Finset ι)) le_top) (v a))
        fun i => partClass R (∅ : Finset ι) i.1) n := by
  let g : σ ≃ σ ⊕ ↥(∅ : Finset ι) :=
    ⟨Sum.inl, Sum.elim id isEmptyElim, fun _ => rfl, fun a => by
      rcases a with a | i
      · rfl
      · exact isEmptyElim i⟩
  refine (isFreelyGeneratedAt_of_equiv g
    (wt' := wt) (hwt' := hwt) (v' := fun a => singularCohomologyB.map R R (wt a)
      (orbitSpaceMap (H := torusPart (∅ : Finset ι)) le_top) (v a))
    ?_ ?_ n).1 ?_
  · exact fun a => rfl
  · exact fun a => rfl
  let p := toOrbitSpace (Q := P × (ι → NonzeroSeq)) (torusPart (∅ : Finset ι))
  have hp : Function.Bijective p := ⟨fun x y hxy => by
    obtain ⟨k, rfl⟩ := toOrbitSpace_eq_iff.1 hxy
    rw [Subgroup.smul_def, show k.1 = 1 from funext fun i => k.2 i (Finset.notMem_empty i),
      one_smul], Quotient.mk_surjective⟩
  let e : (P × (ι → NonzeroSeq)) ≃ₜ
      OrbitSpace (torusPart (∅ : Finset ι)) (P × (ι → NonzeroSeq)) :=
    (Equiv.ofBijective p hp).toHomeomorphOfContinuousOpen p.continuous
      (isOpenQuotientMap_toOrbitSpace _).isOpenMap
  refine (isFreelyGeneratedAt_map (f := p)
    (singularCohomologyB.bijective_map_of_homotopyEquiv e.toHomotopyEquiv p rfl n)).1 ?_
  have hfun : (fun a => singularCohomologyB.map R R (wt a) p (singularCohomologyB.map R R (wt a)
      (orbitSpaceMap (H := torusPart (∅ : Finset ι)) le_top) (v a))) =
      fun a => singularCohomologyB.map R R (wt a) toHomotopyQuotient (v a) := funext fun a => by
    rw [singularCohomologyB.map_map]
    rfl
  rw [hfun]
  exact h

omit [Fintype ι] in
/-- The step of the induction along the coordinates. -/
theorem isFreelyGeneratedAt_part_insert [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∉ s)
    (ih : ∀ n ≤ K, IsFreelyGeneratedAt R (sumWeight ↥s wt) (even_sumWeight (hwt := hwt) ↥s)
      (sumClasses (fun a => singularCohomologyB.map R R (wt a)
        (orbitSpaceMap (H := torusPart s) le_top) (v a)) fun j => partClass R s j.1) n) :
    ∀ n ≤ K, IsFreelyGeneratedAt R (sumWeight ↥(insert i s) wt)
      (even_sumWeight (hwt := hwt) ↥(insert i s))
      (sumClasses (fun a => singularCohomologyB.map R R (wt a)
        (orbitSpaceMap (H := torusPart (insert i s)) le_top) (v a))
        fun j => partClass R (insert i s) j.1) n := by
  have hle : torusPart s ≤ torusPart (insert i s) := fun t ht j hj =>
    ht j fun h => hj (Finset.mem_insert_of_mem h)
  have hH : ∀ t, t ∈ torusPart s ↔ ∃ ht : t ∈ torusPart (insert i s),
      ((Pi.evalMonoidHom (fun _ : ι => ℂˣ) i).comp (torusPart (insert i s)).subtype)
        ⟨t, ht⟩ = 1 := fun t => by
    refine ⟨fun ht => ⟨hle ht, ht i hi⟩, fun ⟨ht, h1⟩ j hj => ?_⟩
    rcases eq_or_ne j i with rfl | hji
    · exact h1
    · exact ht j fun h => (Finset.mem_insert.1 h).elim hji hj
  let sec : C(ℂˣ, ι → ℂˣ) := ⟨fun z => Pi.mulSingle (M := fun _ : ι => ℂˣ) i z,
    continuous_mulSingle (A := fun _ : ι => ℂˣ) i⟩
  obtain ⟨hlow, hker, hinj⟩ := (coordinateFrame (P := P) (torusPart (insert i s)) i).gysin hH sec
    (fun z j hj => Pi.mulSingle_eq_of_ne (M := fun _ : ι => ℂˣ)
      (fun h : j = i => hj (h.symm ▸ Finset.mem_insert_self i s)) z)
    (fun z => Pi.mulSingle_eq_same (M := fun _ : ι => ℂˣ) i z) R
  have hcomp : ∀ {m : ℕ} (b : singularCohomologyB R (HomotopyQuotient ι P) R m),
      singularCohomologyB.map R R m (orbitSpaceMap (CharacterFrame.kernel_le hH))
        (singularCohomologyB.map R R m (orbitSpaceMap (H := torusPart (insert i s)) le_top) b) =
      singularCohomologyB.map R R m (orbitSpaceMap (H := torusPart s) le_top) b := fun b => by
    rw [singularCohomologyB.map_map]
    refine congrArg (fun f => singularCohomologyB.map R R _ f b) (ContinuousMap.ext fun u => ?_)
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective u
    rfl
  intro n hn
  have hY : ∀ m ≤ K, IsFreelyGeneratedAt R (sumWeight ↥s wt) (even_sumWeight (hwt := hwt) ↥s)
      (fun a => singularCohomologyB.map R R _ (orbitSpaceMap (CharacterFrame.kernel_le hH))
        (sumClasses (fun a => singularCohomologyB.map R R (wt a)
          (orbitSpaceMap (H := torusPart (insert i s)) le_top) (v a))
          (fun j : ↥s => partClass R (insert i s) j.1) a)) m := fun m hm => by
    convert ih m hm using 1
    funext a
    cases a with
    | inl a => exact hcomp (v a)
    | inr j => exact hcomp (coordinateClass ι P R j.1)
  have hstep := isFreelyGeneratedAt_option hlow hker hinj hY n hn
  let g : Option (σ ⊕ ↥s) → σ ⊕ ↥(insert i s) := fun o =>
    match o with
    | none => Sum.inr ⟨i, Finset.mem_insert_self i s⟩
    | some (Sum.inl a) => Sum.inl a
    | some (Sum.inr j) => Sum.inr ⟨j.1, Finset.mem_insert_of_mem j.2⟩
  have hg : Function.Bijective g := by
    refine ⟨?_, ?_⟩
    · rintro (_ | a | ⟨j, hj⟩) (_ | b | ⟨k, hk⟩) h <;> simp [g] at h <;> subst_vars <;>
        first | rfl | exact absurd hj hi | exact absurd hk hi
    · rintro (a | ⟨j, hj⟩)
      · exact ⟨some (Sum.inl a), rfl⟩
      · rcases eq_or_ne j i with rfl | hji
        · exact ⟨none, rfl⟩
        · exact ⟨some (Sum.inr ⟨j, (Finset.mem_insert.1 hj).resolve_left hji⟩), rfl⟩
  refine (isFreelyGeneratedAt_of_equiv (Equiv.ofBijective g hg) ?_ ?_ n).1 hstep
  · rintro (_ | a | j) <;> rfl
  · rintro (_ | a | j)
    · exact congrArg _ (map_orbitSpaceMap_euler R le_top i)
    · rfl
    · rfl

omit [Fintype ι] in
/-- The induction along the coordinates. -/
theorem isFreelyGeneratedAt_part
    (h : ∀ n ≤ K, IsFreelyGeneratedAt R wt hwt
      (fun a => singularCohomologyB.map R R (wt a) toHomotopyQuotient (v a)) n) (s : Finset ι) :
    ∀ n ≤ K, IsFreelyGeneratedAt R (sumWeight ↥s wt) (even_sumWeight (hwt := hwt) ↥s)
      (sumClasses (fun a => singularCohomologyB.map R R (wt a)
        (orbitSpaceMap (H := torusPart s) le_top) (v a)) fun i => partClass R s i.1) n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun n hn => isFreelyGeneratedAt_part_empty R (h n hn)
  | insert i s hi ih => exact isFreelyGeneratedAt_part_insert (hwt := hwt) R hi ih

/-- **The cohomology of the homotopy quotient.**  Classes whose pull-backs generate the cohomology
of the product freely up to degree `K` generate that of the orbit space freely up to degree `K`
with the classes of the coordinates. -/
theorem isFreelyGeneratedAt_homotopyQuotient
    (h : ∀ n ≤ K, IsFreelyGeneratedAt R wt hwt
      (fun a => singularCohomologyB.map R R (wt a) toHomotopyQuotient (v a)) n) :
    ∀ n ≤ K, IsFreelyGeneratedAt R (sumWeight ι wt) (even_sumWeight (hwt := hwt) ι)
      (sumClasses v (coordinateClass ι P R)) n := by
  intro n hn
  have h' := isFreelyGeneratedAt_part R h Finset.univ n hn
  let back : C(HomotopyQuotient ι P,
      OrbitSpace (torusPart (Finset.univ : Finset ι)) (P × (ι → NonzeroSeq))) :=
    orbitSpaceMap fun t _ i hi => absurd (Finset.mem_univ i) hi
  have h1 : (orbitSpaceMap (H := torusPart (Finset.univ : Finset ι)) le_top).comp back =
      ContinuousMap.id (HomotopyQuotient ι P) := ContinuousMap.ext fun u => by
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective u
    rfl
  have h2 : back.comp (orbitSpaceMap (H := torusPart (Finset.univ : Finset ι)) le_top) =
      ContinuousMap.id _ := ContinuousMap.ext fun u => by
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective u
    rfl
  refine (isFreelyGeneratedAt_of_equiv (Equiv.sumCongr (Equiv.refl σ)
    (Equiv.subtypeUnivEquiv fun i : ι => Finset.mem_univ i))
    (wt' := sumWeight ↥(Finset.univ : Finset ι) wt) (hwt' := even_sumWeight (hwt := hwt) _)
    (v' := sumClasses v fun i : ↥(Finset.univ : Finset ι) => coordinateClass ι P R i.1)
    ?_ ?_ n).1 ?_
  · rintro (a | j) <;> rfl
  · rintro (a | j) <;> rfl
  refine (isFreelyGeneratedAt_map (f := orbitSpaceMap (H := torusPart (Finset.univ : Finset ι))
    le_top) (Function.bijective_iff_has_inverse.2 ⟨singularCohomologyB.map R R n back,
      fun b => ?_, fun b => ?_⟩)).1 ?_
  · rw [singularCohomologyB.map_map, h1, singularCohomologyB.map_id]
    rfl
  · rw [singularCohomologyB.map_map, h2, singularCohomologyB.map_id]
    rfl
  · convert h' using 1
    funext a
    cases a <;> rfl

section Natural

variable {ι' : Type} {P' : Type} [TopologicalSpace P'] [MulAction (ι' → ℂˣ) P']
  [ContinuousSMul (ι' → ℂˣ) P'] (f : ι' → ι) (g : C(P, P'))
  (hg : ∀ (t : ι → ℂˣ) x, g (t • x) = (fun j => t (f j)) • g x)

/-- An equivariant map along a map of coordinates, on the homotopy quotients. -/
def homotopyQuotientMap : C(HomotopyQuotient ι P, HomotopyQuotient ι' P') :=
  CharacterFrame.orbitSpaceLift
    { toFun := fun t => ⟨fun j => t.1 (f j), Subgroup.mem_top _⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
    ⟨fun x => (g x.1, fun j => x.2 (f j)), by fun_prop⟩
    fun t x => Prod.ext (hg t.1 x.1) rfl

omit [Fintype ι] in
/-- **Naturality of the coordinate classes.** -/
theorem map_coordinateClass (j : ι') :
    singularCohomologyB.map R R 2 (homotopyQuotientMap f g hg) (coordinateClass ι' P' R j) =
      coordinateClass ι P R (f j) :=
  CharacterFrame.map_euler _ _ R _ (fun _ => rfl) _ _

end Natural

end StableMappingClass.Recon
