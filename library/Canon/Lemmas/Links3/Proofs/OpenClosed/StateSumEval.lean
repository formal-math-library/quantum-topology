import Canon.Lemmas.OpenClosedTFT.FunctorGenerators
import Canon.Published3.OpenClosed.Theory

/-!
# The state sum is the theory of a knowledgeable Frobenius algebra

The classification of open-closed theories evaluates a surface in a knowledgeable Frobenius algebra
by a state sum.  On the generators both the state sum and the official theory of the algebra are its
structure maps, and so they agree on every surface.

## Main results

* `Published3.Links.StateSumEval.states_eq`: the state spaces.
* `Published3.Links.StateSumEval.theory_map_eq`: the values of the surfaces.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj OpenClosedTFT OpenClosedTFT.StateSum
open OpenClosedWord Published3.KnowledgeableFrobenius Published3.OpenClosed

attribute [local instance] Functor.obj.instComonObj FrobeniusObj.map

universe v u

noncomputable section

namespace Published3.Links.StateSumEval

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]
  (K : KnowledgeableFrobenius V)

/-- The state space of a word is the object of the word. -/
theorem states_eq : ∀ l : List (Fin 2), states K l = wordObj K l
  | [] => rfl
  | 0 :: l => congrArg (K.C ⊗ ·) (states_eq l)
  | 1 :: l => congrArg (K.A ⊗ ·) (states_eq l)

omit [SymmetricCategory V] in
/-- A monoidal functor compares `F (w ⊗ 𝟙)` with `F w ⊗ 𝟙` by the unitors. -/
theorem δ_unit {W : Type*} [Category W] [MonoidalCategory W] (F : W ⥤ V) [F.OplaxMonoidal] {w : W}
    {Y : V} (e : F.obj w ⟶ Y) :
    F.map (ρ_ w).inv ≫ Functor.OplaxMonoidal.δ F w (𝟙_ _) ≫ (e ⊗ₘ Functor.OplaxMonoidal.η F) =
      e ≫ (ρ_ Y).inv := by
  rw [tensorHom_def', rightUnitor_inv_naturality, Functor.OplaxMonoidal.right_unitality]
  simp only [Category.assoc]

/-- The official theory has the identity as its comparison of the empty word. -/
theorem ε_eq_id : Functor.LaxMonoidal.ε (theory K).toFunctor = 𝟙 (𝟙_ V) :=
  (Functor.Monoidal.transport_ε ((theory.realization K).toFunctor.isoCopyObj
    (fun v => states K v.seq) fun v => theory.statesIso K v.seq)).trans
    (Functor.Monoidal.ε_η (theory.realization K).toFunctor)

/-- The states of an interval are compared with the algebra by a unitor. -/
theorem statesIso_hom_interval :
    (theory.statesIso K [1]).hom = (isoA (theory.realizationIso K)).hom ≫ (ρ_ K.A).inv :=
  ((Category.id_comp _).symm.trans
    (congrArg (· ≫ _) ((theory.realization K).toFunctor.map_id interval).symm)).trans
    (δ_unit (theory.realization K).toFunctor (isoA (theory.realizationIso K)).hom)

/-- The states of a circle are compared with the algebra by a unitor. -/
theorem statesIso_hom_circle :
    (theory.statesIso K [0]).hom = (isoC (theory.realizationIso K)).hom ≫ (ρ_ K.C).inv :=
  ((Category.id_comp _).symm.trans
    (congrArg (· ≫ _) ((theory.realization K).toFunctor.map_id circle).symm)).trans
    (δ_unit (theory.realization K).toFunctor (isoC (theory.realizationIso K)).hom)

/-- The algebra of the official theory of `K` is `K`, by the unitors. -/
theorem exists_iso_map_theory : ∃ e : map (theory K).toFunctor knowledgeableFrobenius ≅ K,
    e.hom.homA = (ρ_ K.A).hom ∧ e.hom.homC = (ρ_ K.C).hom :=
  ⟨(evaluation V knowledgeableFrobenius).mapIso
    (BraidedFunctor.isoCopyObj (theory.realization K) _ fun v => theory.statesIso K v.seq).symm ≪≫
      theory.realizationIso K,
    (Iso.inv_comp_eq (theory.statesIso K [1])).2
      ((Iso.comp_inv_eq (ρ_ K.A)).1 (statesIso_hom_interval K).symm),
    (Iso.inv_comp_eq (theory.statesIso K [0])).2
      ((Iso.comp_inv_eq (ρ_ K.C)).1 (statesIso_hom_circle K).symm)⟩

/-- The state sums as an open-closed theory. -/
def stateSumTheory : OpenClosedTQFT V where
  toFunctor := stateSumFunctor K

/-- The state sums of the generators are the structure maps. -/
theorem exists_iso_stateSum : ∃ e : map (stateSumFunctor K) knowledgeableFrobenius ≅ K,
    e.hom.homA = (ρ_ K.A).hom ∧ e.hom.homC = (ρ_ K.C).hom := by
  have hA : IsMonHom (M := (map (stateSumFunctor K) knowledgeableFrobenius).A) (ρ_ K.A).hom :=
    { one_hom := by
        change (𝟙 (𝟙_ V) ≫ (stateSumFunctor K).map planarGenerators.oneA) ≫ (ρ_ K.A).hom = η[K.A]
        exact (congrArg (fun f => (𝟙 (𝟙_ V) ≫ f) ≫ (ρ_ K.A).hom)
          (planarGenerators.map_oneA K)).trans (by simp)
      mul_hom := by
        change ((SymmetricWord.append (letterObj K) [1] [1]).inv ≫
          (stateSumFunctor K).map planarGenerators.mulA) ≫ (ρ_ K.A).hom =
            ((ρ_ K.A).hom ⊗ₘ (ρ_ K.A).hom) ≫ μ[K.A]
        rw [PlanarGenerators.map_mulA, SymmetricWord.append_cons_inv,
          SymmetricWord.append_nil_left_inv]
        monoidal }
  have hC : IsMonHom (M := (map (stateSumFunctor K) knowledgeableFrobenius).C) (ρ_ K.C).hom :=
    { one_hom := by
        change (𝟙 (𝟙_ V) ≫ (stateSumFunctor K).map planarGenerators.oneC) ≫ (ρ_ K.C).hom = η[K.C]
        exact (congrArg (fun f => (𝟙 (𝟙_ V) ≫ f) ≫ (ρ_ K.C).hom)
          (planarGenerators.map_oneC K)).trans (by simp)
      mul_hom := by
        change ((SymmetricWord.append (letterObj K) [0] [0]).inv ≫
          (stateSumFunctor K).map planarGenerators.mulC) ≫ (ρ_ K.C).hom =
            ((ρ_ K.C).hom ⊗ₘ (ρ_ K.C).hom) ≫ μ[K.C]
        rw [PlanarGenerators.map_mulC, SymmetricWord.append_cons_inv,
          SymmetricWord.append_nil_left_inv]
        monoidal }
  have hεA : (ρ_ K.A).hom ≫ ε[K.A] =
      (stateSumFunctor K).map planarGenerators.counitA ≫ 𝟙 (𝟙_ V) := by
    rw [PlanarGenerators.map_counitA]
    exact (Category.comp_id _).symm
  have hεC : (ρ_ K.C).hom ≫ ε[K.C] =
      (stateSumFunctor K).map planarGenerators.counitC ≫ 𝟙 (𝟙_ V) := by
    rw [PlanarGenerators.map_counitC]
    exact (Category.comp_id _).symm
  have : IsFrobeniusHom (M := (map (stateSumFunctor K) knowledgeableFrobenius).A) (ρ_ K.A).hom :=
    { toIsMonHom := hA
      toIsComonHom := isComonHom_of_isMonHom _ hεA }
  have : IsFrobeniusHom (M := (map (stateSumFunctor K) knowledgeableFrobenius).C) (ρ_ K.C).hom :=
    { toIsMonHom := hC
      toIsComonHom := isComonHom_of_isMonHom _ hεC }
  refine ⟨isoMk (P := map (stateSumFunctor K) knowledgeableFrobenius) (ρ_ K.A) (ρ_ K.C) ?_ ?_,
    rfl, rfl⟩
  · change (stateSumFunctor K).map planarGenerators.ι ≫ (ρ_ K.A).hom = (ρ_ K.C).hom ≫ K.ι
    exact ((Iso.eq_comp_inv (ρ_ K.A)).1
      ((planarGenerators.map_ι K).trans (Category.assoc _ _ _).symm))
  · change (stateSumFunctor K).map planarGenerators.ιStar ≫ (ρ_ K.C).hom =
      (ρ_ K.A).hom ≫ K.ιStar
    exact ((Iso.eq_comp_inv (ρ_ K.C)).1
      ((planarGenerators.map_ιStar K).trans (Category.assoc _ _ _).symm))

/-- The state sums and the official theory are isomorphic, by the identity of an interval and of a
circle. -/
theorem exists_iso_theory : ∃ θ : theory K ≅ stateSumTheory K,
    θ.hom.hom.app interval = 𝟙 (K.A ⊗ 𝟙_ V) ∧ θ.hom.hom.app circle = 𝟙 (K.C ⊗ 𝟙_ V) := by
  obtain ⟨e, hA, hC⟩ := exists_iso_map_theory K
  obtain ⟨e', hA', hC'⟩ := exists_iso_stateSum K
  have h := (evaluation V knowledgeableFrobenius).map_preimage (X := theory K)
    (Y := stateSumTheory K) (e ≪≫ e'.symm).hom
  refine ⟨(evaluation V knowledgeableFrobenius).preimageIso (e ≪≫ e'.symm), ?_, ?_⟩
  · refine (congrArg KnowledgeableFrobenius.Hom.homA h).trans ?_
    exact (Iso.comp_inv_eq (isoA e')).2 ((hA.trans hA'.symm).trans (Category.id_comp _).symm)
  · refine (congrArg KnowledgeableFrobenius.Hom.homC h).trans ?_
    exact (Iso.comp_inv_eq (isoC e')).2 ((hC.trans hC'.symm).trans (Category.id_comp _).symm)

omit [SymmetricCategory V] in
/-- A comparison map that is transported along isomorphisms. -/
theorem comparison {X A S Y T P : V} (a : X ≅ A) (s : X ≅ S) (t : Y ≅ T) (m : X ⊗ Y ⟶ P)
    (d : P ⟶ X ⊗ Y) (h : m ≫ d = 𝟙 _) (r : A ⟶ S) (hr : s.hom = a.hom ≫ r) :
    ((a.inv ⊗ₘ t.inv) ≫ m) ≫ d ≫ (s.hom ⊗ₘ t.hom) = r ▷ T := by
  rw [Category.assoc, reassoc_of% h, tensorHom_comp_tensorHom, Iso.inv_hom_id, tensorHom_id, hr,
    Iso.inv_hom_id_assoc]

/-- The comparison map of the official theory for an interval and a word. -/
theorem δ_theory_interval (l : OpenClosedWord) :
    Functor.OplaxMonoidal.δ (theory K).toFunctor interval l = (ρ_ K.A).inv ▷ states K l.seq :=
  (Functor.Monoidal.transport_δ ((theory.realization K).toFunctor.isoCopyObj
    (fun v => states K v.seq) fun v => theory.statesIso K v.seq) interval l).trans <|
    comparison (isoA (theory.realizationIso K)) (theory.statesIso K [1]) (theory.statesIso K l.seq)
      _ _ (Functor.Monoidal.μ_δ (theory.realization K).toFunctor interval l) _
      (statesIso_hom_interval K)

/-- The comparison map of the official theory for a circle and a word. -/
theorem δ_theory_circle (l : OpenClosedWord) :
    Functor.OplaxMonoidal.δ (theory K).toFunctor circle l = (ρ_ K.C).inv ▷ states K l.seq :=
  (Functor.Monoidal.transport_δ ((theory.realization K).toFunctor.isoCopyObj
    (fun v => states K v.seq) fun v => theory.statesIso K v.seq) circle l).trans <|
    comparison (isoC (theory.realizationIso K)) (theory.statesIso K [0]) (theory.statesIso K l.seq)
      _ _ (Functor.Monoidal.μ_δ (theory.realization K).toFunctor circle l) _
      (statesIso_hom_circle K)

omit [SymmetricCategory V] in
/-- An identification, with a further factor in front. -/
theorem cons_eqToHom (A : V) {X Y : V} (h : X = Y) :
    (ρ_ A).inv ▷ X ≫ (𝟙 (A ⊗ 𝟙_ V) ⊗ₘ eqToHom h) ≫ (α_ A (𝟙_ V) Y).hom ≫ A ◁ (λ_ Y).hom =
      eqToHom (congrArg (A ⊗ ·) h) := by
  subst h
  simp

/-- An isomorphism of the two theories that is the identity of an interval and of a circle is the
identity of every word. -/
theorem app_eq {θ : theory K ⟶ stateSumTheory K} (hA : θ.hom.app interval = 𝟙 (K.A ⊗ 𝟙_ V))
    (hC : θ.hom.app circle = 𝟙 (K.C ⊗ 𝟙_ V)) :
    ∀ l : List (Fin 2), θ.hom.app ⟨l⟩ = eqToHom (states_eq K l)
  | [] => by
    have h := NatTrans.IsMonoidal.unit (τ := θ.hom)
    rw [ε_eq_id] at h
    exact (Category.id_comp _).symm.trans h
  | 0 :: l => by
    have h := NatTrans.IsMonoidal.tensor (τ := θ.hom) circle ⟨l⟩
    rw [hC, app_eq hA hC l] at h
    refine (Functor.Monoidal.δ_μ_assoc (theory K).toFunctor circle ⟨l⟩ _).symm.trans ?_
    exact (congrArg₂ (· ≫ ·) (δ_theory_circle K ⟨l⟩) h).trans (cons_eqToHom K.C (states_eq K l))
  | 1 :: l => by
    have h := NatTrans.IsMonoidal.tensor (τ := θ.hom) interval ⟨l⟩
    rw [hA, app_eq hA hC l] at h
    refine (Functor.Monoidal.δ_μ_assoc (theory K).toFunctor interval ⟨l⟩ _).symm.trans ?_
    exact (congrArg₂ (· ≫ ·) (δ_theory_interval K ⟨l⟩) h).trans (cons_eqToHom K.A (states_eq K l))

/-- **The state sum of a surface** is its value in the official theory of the algebra. -/
theorem theory_map_eq {l m : OpenClosedWord} {f : l ⟶ m}
    {d : SurfaceDatum.{0, 0, 0} (HomCircles l m) (HomIntervals l m)} (h : HasData f d) :
    (theory K).map f =
      eqToHom (states_eq K l.seq) ≫ StateSum.eval K d ≫ eqToHom (states_eq K m.seq).symm := by
  obtain ⟨θ, hA, hC⟩ := exists_iso_theory K
  have hθ := θ.hom.hom.naturality f
  rw [app_eq K hA hC l.seq, app_eq K hA hC m.seq] at hθ
  exact (((comp_eqToHom_iff _ _ _).1 hθ).trans (Category.assoc _ _ _)).trans
    (congrArg (_ ≫ · ≫ _) (stateSumFunctor_map K h))

end Published3.Links.StateSumEval
