import Canon.Other.Proofs.Lemmas.Category.MultiadditiveTensor.MapFunctor
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.GradedInvariance
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.FilledBracket
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Isomorphisms
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.BracketRenumbering
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.NestedFunctor
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.RadialFilling
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.TensorPlanarAlgebra
import Canon.Other.Proofs.LinkHomology.BarNatan.DottedKob

/-!
# Planar algebras of complexes of dotted cobordisms

Arc diagrams act on dotted cobordisms as they act on cobordisms: reading among dotted cobordisms
intertwines the actions, radial diagrams act as identities and composite diagrams as composites,
also with the degree shifts. So the dotted and the graded `Kob` are planar algebras, and the
bracket of a filled diagram is the operation on the brackets of the pieces.
-/

noncomputable section

namespace Canon.ArcCode

open BarNatan CategoryTheory

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} (D : ArcCode k l) (R : Type*) [CommRing R]

/-- Reading among dotted cobordisms intertwines the actions of arc diagrams. -/
def toDottedActionIso :
    Functor.pi (fun i => UndottedCob.toDotted R (k i)) ⋙ D.dottedFunctor R ≅
      D.cobFunctor R ⋙ UndottedCob.toDotted R l :=
  NatIso.ofComponents (fun X => Iso.refl _) fun {X Y} f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    show D.fillLocal (dottedRelations R) (fun i => localToDotted _ _ (f i).1) =
      localToDotted _ _ (D.fillLocal (localRelations R) fun i => (f i).1)
    obtain ⟨x, hx⟩ : ∃ x : ∀ i, _, (fun i => Submodule.Quotient.mk (x i)) = fun i => (f i).1 :=
      ⟨fun i => (f i).1.out, funext fun i => Submodule.Quotient.mk_out _⟩
    rw [show (fun i => localToDotted _ _ (f i).1) = fun i => Submodule.Quotient.mk (x i) from
      funext fun i => by rw [← congrFun hx i]; rfl, ← hx]
    simp only [fillLocal_mk]
    rfl

/-- The isomorphism of dotted cobordisms that renames circles. -/
abbrev dottedRelabelIso {n : ℕ} {S T : Smoothing n} (ε : S.Circle ≃ T.Circle)
    (hm : T.matching = S.matching) : (⟨S⟩ : DottedCob R n) ≅ ⟨T⟩ :=
  (UndottedCob.toDotted R n).mapIso (UndottedCob.relabelIso ε hm)

theorem dottedRelabelIso_mem_homogeneous {n : ℕ} {S T : Smoothing n} (ε : S.Circle ≃ T.Circle)
    (hm : T.matching = S.matching) :
    (dottedRelabelIso R ε hm).hom ∈ DottedCob.homogeneous R 0 _ _ ∧
      (dottedRelabelIso R ε hm).inv ∈ DottedCob.homogeneous R 0 _ _ :=
  ⟨Submodule.subset_span ⟨_, Cobordism.degree_relabel ε hm,
      (localToDotted_localClass _).symm⟩,
    Submodule.subset_span ⟨_, Cobordism.degree_relabel ε.symm hm.symm,
      (localToDotted_localClass _).symm⟩⟩

/-- The radial diagram acts on dotted cobordisms as the identity. -/
def dottedRadialIso {n : ℕ} :
    (radial n).dottedFunctor R ≅ CategoryTheory.Pi.eval (fun _ : Fin 1 => DottedCob R n) 0 :=
  NatIso.ofComponents
    (fun X => eqToIso (congrArg ((radial n).dottedFunctor R).obj
        (funext fun i => congrArg X (Subsingleton.elim i 0))) ≪≫
      dottedRelabelIso R (radialEquiv (X 0).smoothing).symm
        (radial_matching (X 0).smoothing).symm)
    fun {X Y} f => by
      obtain ⟨A, rfl⟩ : ∃ A, X = fun _ => A :=
        ⟨X 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
      obtain ⟨B, rfl⟩ : ∃ B, Y = fun _ => B :=
        ⟨Y 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
      obtain ⟨g, rfl⟩ : ∃ g, (fun _ => g : (fun _ : Fin 1 => A) ⟶ fun _ => B) = f :=
        ⟨f 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
      simp only [eqToIso_refl]
      erw [Iso.refl_trans, Iso.refl_trans]
      show localComp _ (localToDotted _ _ (localClass _ _)) =
        localComp (localToDotted _ _ (localClass _ _)) g
      erw [localToDotted_localClass, localToDotted_localClass]
      exact radial_localComp g

/-- A composite diagram acts on dotted cobordisms in two stages. -/
def dottedCompIso {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ}
    (E : ∀ i, ArcCode (k' i) (k i)) :
    Functor.flattenFunctor (fun i j => DottedCob R (k' i j)) ⋙ (D.comp E).dottedFunctor R ≅
      Functor.pi (fun i => (E i).dottedFunctor R) ⋙ D.dottedFunctor R :=
  NatIso.ofComponents
    (fun X => dottedRelabelIso R (D.nestEquiv E fun i j => (X i j).smoothing)
      (D.nest_matching E _))
    fun {_ _} f => by
      show localComp _ (localToDotted _ _ (localClass _ _)) =
        localComp (localToDotted _ _ (localClass _ _)) _
      erw [localToDotted_localClass, localToDotted_localClass]
      exact D.nest_localComp E (dottedRelations R) f

variable {R}

/-- An isomorphism of dotted cobordisms of degree zero between objects of equal shift. -/
@[simps]
def gradedIso {n : ℕ} {X Y : GradedDottedCob R n} (e : X.toDottedCob ≅ Y.toDottedCob)
    (hs : X.shift = Y.shift) (h : e.hom ∈ DottedCob.homogeneous R 0 _ _ ∧
      e.inv ∈ DottedCob.homogeneous R 0 _ _) : X ≅ Y where
  hom := ⟨e.hom, by rw [hs, sub_self]; exact h.1⟩
  inv := ⟨e.inv, by rw [hs, sub_self]; exact h.2⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

variable (R)

/-- The radial diagram acts on graded dotted cobordisms as the identity. -/
def gradedRadialIso {n : ℕ} :
    (radial n).gradedDottedFunctor R ≅
      CategoryTheory.Pi.eval (fun _ : Fin 1 => GradedDottedCob R n) 0 :=
  NatIso.ofComponents
    (fun X => gradedIso ((dottedRadialIso R).app fun i => (X i).toDottedCob)
      (Fin.sum_univ_one fun i => (X i).shift) (by
        have key : ∀ (Z : Fin 1 → DottedCob R n), ((dottedRadialIso R).app Z).hom ∈
            DottedCob.homogeneous R 0 _ _ ∧
            ((dottedRadialIso R).app Z).inv ∈ DottedCob.homogeneous R 0 _ _ := fun Z => by
          obtain ⟨A, rfl⟩ : ∃ A, Z = fun _ => A :=
            ⟨Z 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
          simp only [dottedRadialIso, NatIso.ofComponents.app, eqToIso_refl]
          erw [Iso.refl_trans]
          exact dottedRelabelIso_mem_homogeneous R _ _
        exact key _))
    fun {X Y} f => Subtype.ext ((dottedRadialIso R).hom.naturality
      (fun i => (f i).1 : (fun i => (X i).toDottedCob) ⟶ fun i => (Y i).toDottedCob))

/-- A composite diagram acts on graded dotted cobordisms in two stages. -/
def gradedCompIso {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ}
    (E : ∀ i, ArcCode (k' i) (k i)) :
    Functor.flattenFunctor (fun i j => GradedDottedCob R (k' i j)) ⋙
        (D.comp E).gradedDottedFunctor R ≅
      Functor.pi (fun i => (E i).gradedDottedFunctor R) ⋙ D.gradedDottedFunctor R :=
  NatIso.ofComponents
    (fun X => gradedIso ((D.dottedCompIso R E).app fun i j => (X i j).toDottedCob)
      (((finSigmaFinEquiv (n := d')).symm.sum_comp
        (fun q : Σ i, Fin (d' i) => (X q.1 q.2).shift)).trans
          (Fintype.sum_sigma' fun i j => (X i j).shift))
      (dottedRelabelIso_mem_homogeneous R _ _))
    fun {X Y} f => Subtype.ext ((D.dottedCompIso R E).hom.naturality
      (fun i j => (f i j).1 :
        (fun i j => (X i j).toDottedCob) ⟶ fun i j => (Y i j).toDottedCob))

end Canon.ArcCode

namespace Canon.BarNatan

open CategoryTheory

variable (R : Type*) [CommRing R]

/-- The dotted `Kob` is a planar algebra, up to isomorphism and up to homotopy equivalence. -/
theorem isPlanarAlgebra_dottedKob :
    IsPlanarAlgebra (P := DottedKob R) (fun _ => IsIsomorphic) (fun D K => D.dottedKobOp K) ∧
      IsPlanarAlgebra (P := DottedKob R) (fun _ => FiniteLengthComplex.IsHomotopyEquivalent)
        (fun D K => D.dottedKobOp K) :=
  ⟨isPlanarAlgebra_tensor_isIsomorphic (fun D => D.dottedFunctor R)
      (fun _ => ArcCode.dottedRadialIso R) fun D E => D.dottedCompIso R E,
    isPlanarAlgebra_tensor_isHomotopyEquivalent (fun D => D.dottedFunctor R)
      (fun _ => ArcCode.dottedRadialIso R) fun D E => D.dottedCompIso R E⟩

/-- The graded `Kob` is a planar algebra, up to isomorphism and up to homotopy equivalence. -/
theorem isPlanarAlgebra_gradedKob :
    IsPlanarAlgebra (P := GradedDottedKob R) (fun _ => IsIsomorphic)
        (fun D K => D.gradedKobOp K) ∧
      IsPlanarAlgebra (P := GradedDottedKob R)
        (fun _ => FiniteLengthComplex.IsHomotopyEquivalent) (fun D K => D.gradedKobOp K) :=
  ⟨isPlanarAlgebra_tensor_isIsomorphic (fun D => D.gradedDottedFunctor R)
      (fun _ => ArcCode.gradedRadialIso R) fun D E => D.gradedCompIso R E,
    isPlanarAlgebra_tensor_isHomotopyEquivalent (fun D => D.gradedDottedFunctor R)
      (fun _ => ArcCode.gradedRadialIso R) fun D E => D.gradedCompIso R E⟩

variable {R}

/-- An isomorphism of the complexes without shifts whose entries have the degrees that the shifts
ask for is an isomorphism of graded complexes. -/
theorem nonempty_graded_iso {n : ℕ} {K L : CochainComplex (Mat_ (GradedDottedCob R n)) ℤ}
    (e : (((GradedDottedCob.forget R n).mapMat_).mapHomologicalComplex _).obj K ≅
      (((GradedDottedCob.forget R n).mapMat_).mapHomologicalComplex _).obj L)
    (h : ∀ r (i : (K.X r).ι) (j : (L.X r).ι),
      e.hom.f r i j ∈ DottedCob.homogeneous R (((K.X r).X i).shift - ((L.X r).X j).shift) _ _ ∧
        e.inv.f r j i ∈
          DottedCob.homogeneous R (((L.X r).X j).shift - ((K.X r).X i).shift) _ _) :
    Nonempty (K ≅ L) := by
  have hf : (((GradedDottedCob.forget R n).mapMat_).mapHomologicalComplex
      (ComplexShape.up ℤ)).Faithful :=
    ⟨fun {A B f g} hfg => HomologicalComplex.hom_ext _ _ fun r => Mat_.hom_ext _ _ fun i j =>
      Subtype.ext (congrFun (congrFun (congrArg (fun φ => HomologicalComplex.Hom.f φ r) hfg) i) j)⟩
  have hm : (GradedDottedCob.forget R n).mapMat_.Faithful :=
    ⟨fun {A B f g} hfg => Mat_.hom_ext _ _ fun i j =>
      Subtype.ext (congrFun (congrFun hfg i) j)⟩
  let M := (GradedDottedCob.forget R n).mapMat_
  let fa : ∀ r, K.X r ⟶ L.X r := fun r i j => ⟨e.hom.f r i j, (h r i j).1⟩
  let fb : ∀ r, L.X r ⟶ K.X r := fun r j i => ⟨e.inv.f r j i, (h r i j).2⟩
  let a : K ⟶ L :=
    { f := fa
      comm' := fun r s _ => M.map_injective ((M.map_comp (fa r) (L.d r s)).trans
        ((e.hom.comm r s).trans (M.map_comp (K.d r s) (fa s)).symm)) }
  let b : L ⟶ K :=
    { f := fb
      comm' := fun r s _ => M.map_injective ((M.map_comp (fb r) (K.d r s)).trans
        ((e.inv.comm r s).trans (M.map_comp (L.d r s) (fb s)).symm)) }
  let F := ((GradedDottedCob.forget R n).mapMat_).mapHomologicalComplex (ComplexShape.up ℤ)
  exact ⟨⟨a, b, F.map_injective ((F.map_comp a b).trans
      (e.hom_inv_id.trans (F.map_id K).symm)),
    F.map_injective ((F.map_comp b a).trans (e.inv_hom_id.trans (F.map_id L).symm))⟩⟩

variable {R : Type*} [CommRing R] {d : ℕ} {k : Fin d → ℕ} {l : ℕ}
  (T : ∀ i, VirtualTangleDiagram (k i)) (hT : ∀ i, (T i).IsPlanar)

/-- The dotted bracket of a filled diagram is the operation on those of the pieces. -/
theorem dottedKobBracket_fill_iso {s : ∀ i, Fin (k i) → Bool} {t : Fin l → Bool}
    (A : PlanarArcDiagram k l) (hA : A.toArcCode.IsDirected s t)
    (hs : ∀ i, (T i).isInward = s i) :
    IsIsomorphic (dottedKobBracket R (A.toArcCode.orientedFill hA T hs)
        (A.toArcCode.isPlanar_orientedFill hA T hs hT))
      (A.dottedKobOp fun i => dottedKobBracket R (T i) (hT i)) := by
  obtain ⟨e⟩ := nonempty_bracket_fill_iso (R := R) T hT A.toArcCode hA hs
  have := fun i => (kobBracket R (T i) (hT i)).property
  exact ⟨ObjectProperty.isoMk _ ((toDottedComplex R l).mapIso e ≪≫
    (Functor.tensorComplexMapIso (fun i => UndottedCob.toDotted R (k i))
      (UndottedCob.toDotted R l) (fun i => (T i).bracket R (hT i))
      (A.toArcCode.toDottedActionIso R)).symm)⟩

/-- The positive crossings of a filled diagram are those of the pieces. -/
theorem numPositive_fill {s : ∀ i, Fin (k i) → Bool} {t : Fin l → Bool} (D : ArcCode k l)
    (hD : D.IsDirected s t) (hs : ∀ i, (T i).isInward = s i) :
    (D.orientedFill hD T hs).numPositive = ∑ i, (T i).numPositive := by
  have key : ∀ {b : ℕ} (E : VirtualTangleDiagram b),
      E.numPositive + E.numNegative = E.numCrossings := fun E => by
    rw [VirtualTangleDiagram.numPositive, VirtualTangleDiagram.numNegative,
      show (Finset.univ.filter fun c => E.isPositive c = false) =
        Finset.univ.filter fun c => ¬ E.isPositive c = true by simp,
      Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have h : (D.orientedFill hD T hs).numPositive + ∑ i, (T i).numNegative =
      (∑ i, (T i).numPositive) + ∑ i, (T i).numNegative := by
    rw [← numNegative_fill T D hD hs, key, numNegative_fill T D hD hs, ← Finset.sum_add_distrib]
    exact Eq.trans (by rfl) (Finset.sum_congr rfl fun i _ => (key (T i)).symm)
  omega

/-- A matrix of dotted cobordisms with all entries of degree zero. -/
def IsDegreeZero {n : ℕ} {M N : Mat_ (DottedCob R n)} (f : M ⟶ N) : Prop :=
  ∀ i j, f i j ∈ DottedCob.homogeneous R 0 (M.X i) (N.X j)

theorem IsDegreeZero.comp {n : ℕ} {M N P : Mat_ (DottedCob R n)} {f : M ⟶ N} {g : N ⟶ P}
    (hf : IsDegreeZero f) (hg : IsDegreeZero g) : IsDegreeZero (f ≫ g) := fun i j => by
  rw [Mat_.comp_apply]
  exact Submodule.sum_mem _ fun z _ => by
    simpa using DottedCob.comp_mem_homogeneous (hf i z) (hg z j)

theorem isDegreeZero_diagonal {n : ℕ} {ι : Type} {_ : Fintype ι} {X Y : ι → DottedCob R n}
    {φ : ∀ i, X i ⟶ Y i} (h : ∀ i, φ i ∈ DottedCob.homogeneous R 0 (X i) (Y i)) :
    IsDegreeZero (Mat_.diagonal φ) := fun i j => by
  by_cases hij : i = j
  · subst hij
    rw [Mat_.diagonal_self]
    exact h i
  · rw [Mat_.diagonal_of_ne _ hij]
    exact Submodule.zero_mem _

theorem isDegreeZero_id {n : ℕ} (M : Mat_ (DottedCob R n)) : IsDegreeZero (𝟙 M) := fun i j => by
  by_cases hij : i = j
  · subst hij
    rw [Mat_.id_apply_self]
    exact DottedCob.id_mem_homogeneous _
  · rw [Mat_.id_apply_of_ne _ _ _ hij]
    exact Submodule.zero_mem _

/-- The tensor product of chain maps of degree zero has degree zero. -/
theorem isDegreeZero_tensorMap (D : ArcCode k l)
    {K L : ∀ i, CochainComplex (Mat_ (DottedCob R (k i))) ℤ}
    [∀ i, Finite (Σ r, ((K i).X r).ι)] [∀ i, Finite (Σ r, ((L i).X r).ι)] (f : ∀ i, K i ⟶ L i)
    (hf : ∀ i r, IsDegreeZero ((f i).f r)) (r : ℤ) :
    IsDegreeZero (((D.dottedFunctor R).tensorMap f).f r) := fun x y => by
  rw [Functor.tensorMap_f_apply]
  have key : ∀ i p q, IsDegreeZero (HomologicalComplex.degreeMatrix (f i) p q) := fun i p q => by
    by_cases h : p = q
    · subst h
      rw [HomologicalComplex.degreeMatrix_self]
      exact hf i p
    · rw [HomologicalComplex.degreeMatrix_of_ne _ h]
      exact fun _ _ => Submodule.zero_mem _
  have := D.dottedFunctor_map_mem_homogeneous (fun _ => (0 : ℤ))
    (fun i => HomologicalComplex.homEntry (f i) (x.1 i) (y.1 i)) fun i => key i _ _ _ _
  simp only [Finset.sum_const_zero] at this
  exact this

/-- The graded bracket of a filled diagram is the operation on those of the pieces, shifts
included. -/
theorem gradedKobBracket_fill_iso {s : ∀ i, Fin (k i) → Bool} {t : Fin l → Bool}
    (A : PlanarArcDiagram k l) (hA : A.toArcCode.IsDirected s t)
    (hs : ∀ i, (T i).isInward = s i) :
    IsIsomorphic (gradedKobBracket R (A.toArcCode.orientedFill hA T hs)
        (A.toArcCode.isPlanar_orientedFill hA T hs hT))
      (A.gradedKobOp fun i => gradedKobBracket R (T i) (hT i)) := by
  obtain ⟨e, he, he'⟩ :=
    exists_bracket_fill_iso_homogeneous (R := R) T hT A.toArcCode hA hs
  have := fun i => (kobBracket R (T i) (hT i)).property
  have := fun i => (gradedKobBracket R (T i) (hT i)).property
  let D := A.toArcCode
  let B := fun i => (T i).bracket R (hT i)
  let K := fun i => (T i).gradedBracket R (hT i)
  have : ∀ i, Finite (Σ r, ((K i).X r).ι) := fun i => (gradedKobBracket R (T i) (hT i)).property
  let G := fun i => (((GradedDottedCob.forget R (k i)).mapMat_).mapHomologicalComplex _).obj (K i)
  let E := fun i => (toDottedComplex R (k i)).obj (B i)
  have : ∀ i, Finite (Σ r, ((G i).X r).ι) := fun i => (gradedKobBracket R (T i) (hT i)).property
  have : ∀ i, Finite (Σ r, ((E i).X r).ι) := fun i => (kobBracket R (T i) (hT i)).property
  let i₀ := forgetGradedBracketIso R (D.orientedFill hA T hs)
    (D.isPlanar_orientedFill hA T hs hT)
  let i₁ := (toDottedComplex R l).mapIso e.symm
  let i₂ := (Functor.tensorComplexMapIso (fun i => UndottedCob.toDotted R (k i))
    (UndottedCob.toDotted R l) B (D.toDottedActionIso R)).symm
  let i₃ : (D.dottedFunctor R).tensorComplex E ≅ (D.dottedFunctor R).tensorComplex G :=
    (D.dottedFunctor R).tensorMapIso fun i => (forgetGradedBracketIso R (T i) (hT i)).symm
  let i₄ := Functor.tensorComplexMapIso (fun i => GradedDottedCob.forget R (k i))
    (GradedDottedCob.forget R l) K
    (NatIso.ofComponents (fun X => Iso.refl _) (fun f => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      rfl) : Functor.pi (fun i => GradedDottedCob.forget R (k i)) ⋙ D.dottedFunctor R ≅
        D.gradedDottedFunctor R ⋙ GradedDottedCob.forget R l)
  have hd : ∀ {n : ℕ} {M : Mat_ (DottedCob R n)}, IsDegreeZero (𝟙 M) := isDegreeZero_id _
  have h : ∀ r, IsDegreeZero ((i₀ ≪≫ i₁ ≪≫ i₂ ≪≫ i₃ ≪≫ i₄).hom.f r) ∧
      IsDegreeZero ((i₀ ≪≫ i₁ ≪≫ i₂ ≪≫ i₃ ≪≫ i₄).inv.f r) := fun r => by
    simp only [Iso.trans_hom, Iso.trans_inv, HomologicalComplex.comp_f]
    have hm : ∀ {p q : CochainComplex (Mat_ (UndottedCob R l)) ℤ} (φ : p ⟶ q),
        IsHomogeneousMap 0 φ → IsDegreeZero (((toDottedComplex R l).map φ).f r) := fun φ hφ i j =>
      UndottedCob.toDotted_mem_homogeneous (hφ r i j)
    have h₀ : IsDegreeZero (i₀.hom.f r) ∧ IsDegreeZero (i₀.inv.f r) :=
      ⟨isDegreeZero_id (((toDottedComplex R l).obj ((D.orientedFill hA T hs).bracket R
          (D.isPlanar_orientedFill hA T hs hT))).X r),
        isDegreeZero_id (((toDottedComplex R l).obj ((D.orientedFill hA T hs).bracket R
          (D.isPlanar_orientedFill hA T hs hT))).X r)⟩
    have h₁ : IsDegreeZero (i₁.hom.f r) ∧ IsDegreeZero (i₁.inv.f r) := ⟨hm _ he', hm _ he⟩
    have h₂ : IsDegreeZero (i₂.hom.f r) ∧ IsDegreeZero (i₂.inv.f r) :=
      ⟨isDegreeZero_diagonal fun _ => DottedCob.id_mem_homogeneous _,
        isDegreeZero_diagonal fun _ => DottedCob.id_mem_homogeneous _⟩
    have h₃ : IsDegreeZero (i₃.hom.f r) ∧ IsDegreeZero (i₃.inv.f r) :=
      ⟨isDegreeZero_tensorMap D (fun i => (forgetGradedBracketIso R (T i) (hT i)).inv)
          (fun _ _ => hd) r,
        isDegreeZero_tensorMap D (fun i => (forgetGradedBracketIso R (T i) (hT i)).hom)
          (fun _ _ => hd) r⟩
    have h₄ : IsDegreeZero (i₄.hom.f r) ∧ IsDegreeZero (i₄.inv.f r) :=
      ⟨isDegreeZero_diagonal fun _ => DottedCob.id_mem_homogeneous _,
        isDegreeZero_diagonal fun _ => DottedCob.id_mem_homogeneous _⟩
    exact ⟨h₀.1.comp (h₁.1.comp (h₂.1.comp (h₃.1.comp h₄.1))),
      (((h₄.2.comp h₃.2).comp h₂.2).comp h₁.2).comp h₀.2⟩
  obtain ⟨i⟩ := nonempty_graded_iso (K := (D.orientedFill hA T hs).gradedBracket R
      (D.isPlanar_orientedFill hA T hs hT))
    (L := (D.gradedDottedFunctor R).tensorComplex K) (i₀ ≪≫ i₁ ≪≫ i₂ ≪≫ i₃ ≪≫ i₄)
    (fun r (B : (D.orientedFill hA T hs).Layer r) x => by
      have hshift : ((((D.orientedFill hA T hs).gradedBracket R
          (D.isPlanar_orientedFill hA T hs hT)).X r).X B).shift =
          ((((D.gradedDottedFunctor R).tensorComplex K).X r).X x).shift := by
        show r + ((D.orientedFill hA T hs).numPositive : ℤ) -
            (D.orientedFill hA T hs).numNegative =
          ∑ i, ((x.1 i).1 + ((T i).numPositive : ℤ) - (T i).numNegative)
        rw [numPositive_fill T D hA hs, numNegative_fill T D hA hs, Finset.sum_sub_distrib,
          Finset.sum_add_distrib, Nat.cast_sum, Nat.cast_sum,
          show ∑ i, (x.1 i).1 = r from x.2]
      rw [hshift, sub_self]
      exact ⟨(h r).1 B x, (h r).2 x B⟩)
  exact ⟨ObjectProperty.isoMk _ i⟩

open VirtualTangleDiagram UnorientedVirtualTangleDiagram in
/-- The graded bracket does not depend on the numbering of the crossings. -/
theorem gradedKobBracket_iso_of_isIso {b : ℕ} {D D' : VirtualTangleDiagram b} (h : D.IsIso D')
    (hD : D.IsPlanar) (hD' : D'.IsPlanar) :
    IsIsomorphic (gradedKobBracket R D hD) (gradedKobBracket R D' hD') := by
  obtain ⟨hfree, -, e, hsign, hedge⟩ := h
  obtain ⟨g, hg, hg₀⟩ := exists_renumberIso (k := R) hedge (finCongr hfree) hsign hD hD'
  have hnum : D'.numNegative = D.numNegative := numNegative_eq_of_renumber e hsign
  have hpos : D'.numPositive = D.numPositive := by
    rw [numPositive, numPositive, ← Finset.card_map e.toEmbedding]
    congr 1
    ext c
    obtain ⟨c, rfl⟩ := e.surjective c
    simp [hsign]
  have hφ : ∀ B : Finset (Fin D.numCrossings),
      (renumberState R hedge (finCongr hfree) hD hD' B).hom ∈ UndottedCob.homDegree R 0 _ _ ∧
        (renumberState R hedge (finCongr hfree) hD hD' B).inv ∈ UndottedCob.homDegree R 0 _ _ :=
    fun B =>
      ⟨Submodule.smul_mem _ _ (Submodule.subset_span
          ⟨_, _, Cobordism.degree_relabel _ _, rfl⟩),
        Submodule.smul_mem _ _ (Submodule.subset_span
          ⟨_, _, Cobordism.degree_relabel _ _, rfl⟩)⟩
  have hom : IsHomogeneousMap 0 g.hom := fun r B B' => by
    by_cases hB : B' = renumberLayer e hsign r B
    · subst hB
      rw [hg r B]
      exact (hφ B.1).1
    · rw [hg₀ r B B' hB]
      exact Submodule.zero_mem _
  have inv : IsHomogeneousMap 0 g.inv := fun r =>
    inv_mem_homDegree (HomologicalComplex.Hom.isoApp g r) (renumberLayer e hsign r) _
      (fun B => (hφ B.1).2) (hg r) (hg₀ r)
  let i₀ := forgetGradedBracketIso R D hD
  let i₂ := forgetGradedBracketIso R D' hD'
  let i₁ := (toDottedComplex R b).mapIso g
  have hdeg : ∀ r, IsDegreeZero ((i₀ ≪≫ i₁ ≪≫ i₂.symm).hom.f r) ∧
      IsDegreeZero ((i₀ ≪≫ i₁ ≪≫ i₂.symm).inv.f r) := fun r => by
    simp only [Iso.trans_hom, Iso.trans_inv, HomologicalComplex.comp_f]
    let X := ((toDottedComplex R b).obj (D.bracket R hD)).X r
    let X' := ((toDottedComplex R b).obj (D'.bracket R hD')).X r
    have h₀ : IsDegreeZero (i₀.hom.f r) ∧ IsDegreeZero (i₀.inv.f r) :=
      ⟨isDegreeZero_id X, isDegreeZero_id X⟩
    have h₂ : IsDegreeZero (i₂.symm.hom.f r) ∧ IsDegreeZero (i₂.symm.inv.f r) :=
      ⟨isDegreeZero_id X', isDegreeZero_id X'⟩
    have h₁ : IsDegreeZero (i₁.hom.f r) ∧ IsDegreeZero (i₁.inv.f r) :=
      ⟨fun x y => UndottedCob.toDotted_mem_homogeneous (hom r x y),
        fun x y => UndottedCob.toDotted_mem_homogeneous (inv r x y)⟩
    exact ⟨h₀.1.comp (h₁.1.comp h₂.1), (h₂.2.comp h₁.2).comp h₀.2⟩
  obtain ⟨i⟩ := nonempty_graded_iso (K := D.gradedBracket R hD) (L := D'.gradedBracket R hD')
    (i₀ ≪≫ i₁ ≪≫ i₂.symm) fun r (B : D.Layer r) (B' : D'.Layer r) => by
      have hshift : (((D.gradedBracket R hD).X r).X B).shift =
          (((D'.gradedBracket R hD').X r).X B').shift := by
        show r + (D.numPositive : ℤ) - D.numNegative = r + D'.numPositive - D'.numNegative
        rw [hpos, hnum]
      rw [hshift, sub_self]
      exact ⟨(hdeg r).1 B B', (hdeg r).2 B' B⟩
  exact ⟨ObjectProperty.isoMk _ i⟩

end Canon.BarNatan

end
