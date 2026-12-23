import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Fusion
import Canon.Lemmas.ShortProofs.FusionTwo.GradedPaths.Basic
import Canon.Lemmas.ShortProofs.HigherFusion.FiniteSemisimpleTransfer

/-!
# The strict 2-category of graded paths is finite semisimple

Reading a set of vertices as a set of summands and a set of paths as a set of basis vectors
compares paths with graded 2-vector spaces.  The comparison is an equivalence on each category
of 1-morphisms and essentially surjective on objects, so finite semisimplicity carries over.

## Main definitions

* `ShortProofs.GradedPaths.forget`: the comparison with graded 2-vector spaces.

## Main results

* `ShortProofs.GradedPaths.isFiniteSemisimpleTwoCategory`: finite semisimplicity.
-/

open CategoryTheory Bicategory HigherFusion GradedTwoVect
open scoped Classical

noncomputable section

namespace ShortProofs.GradedPaths

variable {k M : Type} [Monoid M] [Field k] {X Y Z : Space k M}

/-- A space as a graded 2-vector space: its vertices are the summands. -/
@[implicit_reducible]
def forgetObj (X : Space k M) : GradedTwoVect k M := ⟨X.pts, fun v => deg v.1⟩

/-- A span as a functor: its paths are the basis vectors. -/
@[implicit_reducible]
def forgetMap (f : X ⟶ Y) : forgetObj X ⟶ forgetObj Y :=
  ⟨f.paths, fun x => ⟨x.1.1, f.src_mem _ x.2⟩, fun x => ⟨_, f.tgt_mem _ x.2⟩,
    fun x => f.deg_eq _ x.2⟩

/-- A 2-morphism as a natural transformation: the same matrix. -/
def forgetMap₂ {f g : X ⟶ Y} (η : f ⟶ g) : forgetMap f ⟶ forgetMap g :=
  ⟨fun x y => mat η x.1 y.1, fun x y h => by
    by_contra hne
    obtain ⟨-, -, e₁, e₂⟩ := mat_supp η hne
    exact h ⟨Subtype.ext e₁, Subtype.ext e₂⟩⟩

theorem forgetMap₂_mat {f g : X ⟶ Y} (η : f ⟶ g) (x : (forgetMap f).basis)
    (y : (forgetMap g).basis) : (forgetMap₂ η).mat x y = mat η x.1 y.1 := rfl

/-- The empty paths are the vertices. -/
def idEquiv (X : Space k M) : (forgetMap (𝟙 X)).basis ≃ (forgetObj X).ι where
  toFun x := ⟨x.1.1, (mem_id.1 x.2).1⟩
  invFun v := ⟨(v.1, []), mem_id.2 ⟨v.2, rfl⟩⟩
  left_inv x := Subtype.ext (Prod.ext rfl (mem_id.1 x.2).2.symm)
  right_inv _ := rfl

omit [Field k] in
theorem idEquiv_src (X : Space k M) :
    ∀ x, (𝟙 (forgetObj X) : forgetObj X ⟶ forgetObj X).src (idEquiv X x) =
      (forgetMap (𝟙 X)).src x :=
  fun _ => rfl

omit [Field k] in
theorem idEquiv_tgt (X : Space k M) :
    ∀ x, (𝟙 (forgetObj X) : forgetObj X ⟶ forgetObj X).tgt (idEquiv X x) =
      (forgetMap (𝟙 X)).tgt x :=
  fun x => Subtype.ext (by
    change x.1.1 = tip x.1.1 x.1.2
    rw [(mem_id.1 x.2).2]
    rfl)

/-- A composite path is a pair of paths that meet. -/
def compEquiv (f : X ⟶ Y) (g : Y ⟶ Z) :
    (forgetMap (f ≫ g)).basis ≃ (forgetMap f ≫ forgetMap g).basis where
  toFun x := Meet.mk (f := forgetMap f) (g := forgetMap g)
    ⟨head f.steps x.1, (mem_comp.1 x.2).1⟩ ⟨rest f.steps x.1, (mem_comp.1 x.2).2⟩
    (Subtype.ext rfl)
  invFun p := ⟨join p.fst.1 p.snd.1,
    join_mem_comp p.fst.2 p.snd.2 (congrArg Subtype.val p.meet)⟩
  left_inv _ := Subtype.ext (join_head_rest _ _)
  right_inv p := Meet.ext (Subtype.ext (head_join (f.length_eq _ p.fst.2) _))
    (Subtype.ext (rest_join (f.length_eq _ p.fst.2) (congrArg Subtype.val p.meet)))

omit [Field k] in
theorem compEquiv_src (f : X ⟶ Y) (g : Y ⟶ Z) :
    ∀ x, (forgetMap f ≫ forgetMap g).src (compEquiv f g x) = (forgetMap (f ≫ g)).src x :=
  fun _ => rfl

omit [Field k] in
theorem compEquiv_tgt (f : X ⟶ Y) (g : Y ⟶ Z) :
    ∀ x, (forgetMap f ≫ forgetMap g).tgt (compEquiv f g x) = (forgetMap (f ≫ g)).tgt x :=
  fun x => Subtype.ext (tip_rest f.steps x.1)

/-- The identification of the paths of two equal spans. -/
def castEquiv {f g : X ⟶ Y} (h : f = g) : (forgetMap f).basis ≃ (forgetMap g).basis :=
  Equiv.subtypeEquivRight fun _ => by rw [h]

omit [Field k] in
theorem castEquiv_src {f g : X ⟶ Y} (h : f = g) :
    ∀ x, (forgetMap g).src (castEquiv h x) = (forgetMap f).src x :=
  fun _ => rfl

omit [Field k] in
theorem castEquiv_tgt {f g : X ⟶ Y} (h : f = g) :
    ∀ x, (forgetMap g).tgt (castEquiv h x) = (forgetMap f).tgt x :=
  fun _ => rfl

/-- The image of an equality is a relabelling. -/
theorem forgetMap₂_eqToHom {f g : X ⟶ Y} (h : f = g) :
    forgetMap₂ (eqToHom h) = monoHom (castEquiv h) (fun _ => (1 : k)) (castEquiv_src h)
      (castEquiv_tgt h) := by
  subst h
  ext x y
  rw [forgetMap₂_mat, eqToHom_refl, mat_id]
  change _ = ite _ _ _
  refine if_congr ?_ rfl rfl
  exact ⟨fun e => Subtype.ext e.1, fun e => ⟨congrArg Subtype.val e, x.2⟩⟩

variable (k M)

/-- The comparison of paths with graded 2-vector spaces. -/
@[simps obj map map₂ mapId mapComp]
def forget : Space k M ⥤ᵖ GradedTwoVect k M where
  obj := forgetObj
  map := forgetMap
  map₂ := forgetMap₂
  mapId X := relabel (idEquiv X) (idEquiv_src X) (idEquiv_tgt X)
  mapComp f g := relabel (compEquiv f g) (compEquiv_src f g) (compEquiv_tgt f g)
  map₂_id f := by
    ext x y
    rw [forgetMap₂_mat, mat_id, GradedTwoVect.id_mat]
    refine if_congr ?_ rfl rfl
    exact ⟨fun e => Subtype.ext e.1, fun e => ⟨congrArg Subtype.val e, x.2⟩⟩
  map₂_comp η θ := by
    ext x y
    rw [forgetMap₂_mat, mat_comp, GradedTwoVect.comp_mat]
    exact (Finset.sum_coe_sort _ fun z => mat η x.1 z * mat θ z y.1).symm
  map₂_whisker_left f _ _ η := by
    ext x y
    simp only [monoIso_hom, monoIso_inv, Units.val_one, inv_one]
    rw [monoHom_comp_mat, comp_monoHom_mat]
    simp only [one_mul, mul_one, Equiv.symm_symm, GradedTwoVect.whiskerLeft_mat, forgetMap₂_mat]
    change mat (wLeft f η) _ _ = _
    rw [mat_wLeft]
    refine if_congr ⟨fun e => Subtype.ext e.1, fun e => ⟨congrArg Subtype.val e, ?_⟩⟩ rfl rfl
    exact (mem_comp.1 x.2).1
  map₂_whisker_right η h := by
    ext x y
    simp only [monoIso_hom, monoIso_inv, Units.val_one, inv_one]
    rw [monoHom_comp_mat, comp_monoHom_mat]
    simp only [one_mul, mul_one, Equiv.symm_symm, GradedTwoVect.whiskerRight_mat, forgetMap₂_mat]
    change mat (wRight η h) _ _ = _
    rw [mat_wRight]
    refine if_congr ⟨fun e => Subtype.ext e.1, fun e => ⟨congrArg Subtype.val e, ?_⟩⟩ rfl rfl
    exact (mem_comp.1 x.2).2
  map₂_associator f g h := by
    simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, forgetMap₂_eqToHom, monoIso_hom,
      monoIso_inv, Units.val_one, inv_one, associator_eq, whiskerLeft_monoHom,
      monoHom_whiskerRight, monoHom_comp, mul_one]
    refine monoHom_congr (fun x => ?_) fun _ => rfl
    apply Subtype.ext
    change x.1 = join (head f.steps (head (f.steps + g.steps) x.1))
      (join (rest f.steps (head (f.steps + g.steps) x.1)) (rest (f.steps + g.steps) x.1))
    rw [head_head, rest_head, ← rest_rest, join_head_rest, join_head_rest]
  map₂_left_unitor f := by
    simp only [Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom, forgetMap₂_eqToHom, monoIso_hom,
      Units.val_one, leftUnitor_eq, monoHom_whiskerRight, monoHom_comp, mul_one]
    refine monoHom_congr (fun x => ?_) fun _ => rfl
    apply Subtype.ext
    change x.1 = rest 0 x.1
    simp [rest, tip]
  map₂_right_unitor f := by
    simp only [Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, forgetMap₂_eqToHom, monoIso_hom,
      Units.val_one, rightUnitor_eq, whiskerLeft_monoHom, monoHom_comp, mul_one]
    refine monoHom_congr (fun x => ?_) fun _ => rfl
    apply Subtype.ext
    change x.1 = head f.steps x.1
    obtain ⟨hh, hr⟩ := mem_comp.1 x.2
    refine Prod.ext rfl (List.take_of_length_le ?_).symm
    exact List.drop_eq_nil_iff.1 (mem_id.1 hr).2

variable {k M}

instance (X Y : Space k M) : ((forget k M).mapFunctor X Y).Additive where
  map_add := GradedTwoVect.hom₂_ext fun _ _ => rfl

instance (X Y : Space k M) : ((forget k M).mapFunctor X Y).Linear k where
  map_smul _ _ := GradedTwoVect.hom₂_ext fun _ _ => rfl

instance (X Y : Space k M) : ((forget k M).mapFunctor X Y).Faithful where
  map_injective {f g η θ} h := cell_ext fun x y => by
    by_cases hx : x ∈ f.paths
    · by_cases hy : y ∈ g.paths
      · exact congrArg (fun t => Hom₂.mat t (⟨x, hx⟩ : (forgetMap f).basis)
          (⟨y, hy⟩ : (forgetMap g).basis)) h
      · exact (Cell.mat_eq_zero_right η x hy).trans (Cell.mat_eq_zero_right θ x hy).symm
    · exact (Cell.mat_eq_zero_left η hx y).trans (Cell.mat_eq_zero_left θ hx y).symm

instance (X Y : Space k M) : ((forget k M).mapFunctor X Y).Full where
  map_surjective {f g} θ := by
    refine ⟨⟨fun x y => if h : x ∈ f.paths ∧ y ∈ g.paths then
      Hom₂.mat θ ⟨x, h.1⟩ ⟨y, h.2⟩ else 0, fun x y hne => ?_⟩, ?_⟩
    · by_cases h : x ∈ f.paths ∧ y ∈ g.paths
      · rw [dif_pos h] at hne
        obtain ⟨e₁, e₂⟩ := Hom₂.ends θ hne
        exact ⟨h.1, h.2, congrArg Subtype.val e₁, congrArg Subtype.val e₂⟩
      · exact absurd (dif_neg h) hne
    · refine GradedTwoVect.hom₂_ext fun x y => ?_
      exact dif_pos ⟨x.2, y.2⟩

/-- Every functor is the image of a set of paths of one step. -/
instance (X Y : Space k M) : ((forget k M).mapFunctor X Y).EssSurj where
  mem_essImage g := by
    let e := Fintype.equivFin g.basis
    let φ : g.basis → Path M := fun b =>
      (Subtype.val (g.src b), [((e b).1, Subtype.val (g.tgt b))])
    have hφ : Function.Injective φ := fun b b' h => by
      simp only [φ, Prod.mk.injEq, List.cons.injEq] at h
      exact e.injective (Fin.ext h.2.1.1)
    let f : X ⟶ Y :=
      { steps := 1
        paths := Finset.univ.image φ
        length_eq := by simp [φ]
        src_mem := by
          simp only [Finset.mem_image]
          rintro _ ⟨b, -, rfl⟩
          exact (g.src b).2
        tgt_mem := by
          simp only [Finset.mem_image]
          rintro _ ⟨b, -, rfl⟩
          exact (g.tgt b).2
        deg_eq := by
          simp only [Finset.mem_image]
          rintro _ ⟨b, -, rfl⟩
          exact g.deg_tgt b }
    let E : g.basis ≃ (forgetMap f).basis :=
      Equiv.ofBijective (fun b => ⟨φ b, Finset.mem_image_of_mem φ (Finset.mem_univ b)⟩)
        ⟨fun b b' h => hφ (congrArg Subtype.val h), fun x => by
          obtain ⟨b, -, hb⟩ := Finset.mem_image.1 x.2
          exact ⟨b, Subtype.ext hb⟩⟩
    exact ⟨f, ⟨(relabel E (fun _ => rfl) fun _ => rfl).symm⟩⟩

theorem isEquivalence_mapFunctor (X Y : Space k M) :
    ((forget k M).mapFunctor X Y).IsEquivalence where

/-- Every graded 2-vector space is equivalent to a set of vertices of length one. -/
theorem exists_equivalence_forget (V : GradedTwoVect k M) :
    ∃ X : Space k M, Nonempty (Bicategory.Equivalence ((forget k M).obj X) V) := by
  let e := Fintype.equivFin V.ι
  let φ : V.ι → Vertex M := fun v => [((e v).1, V.deg v)]
  have hφ : Function.Injective φ := fun v v' h => by
    simp only [φ, List.cons.injEq, Prod.mk.injEq] at h
    exact e.injective (Fin.ext h.1.1)
  let X : Space k M :=
    { len := 1
      pts := Finset.univ.image φ
      length_eq := by simp [φ] }
  let E : V.ι ≃ (forgetObj X).ι :=
    Equiv.ofBijective (fun v => ⟨φ v, Finset.mem_image_of_mem φ (Finset.mem_univ v)⟩)
      ⟨fun v v' h => hφ (congrArg Subtype.val h), fun x => by
        obtain ⟨v, -, hv⟩ := Finset.mem_image.1 x.2
        exact ⟨v, Subtype.ext hv⟩⟩
  obtain ⟨u⟩ := GradedTwoVect.nonempty_equivalence (k := k) E.symm fun x => by
    obtain ⟨v, rfl⟩ := E.surjective x
    rw [Equiv.symm_apply_apply]
    change V.deg v = deg (φ v)
    simp [deg, φ]
  exact ⟨X, ⟨u⟩⟩

variable (k M)

/-- Over an algebraically closed field and with finitely many degrees, the strict 2-category of
graded paths is finite semisimple. -/
theorem isFiniteSemisimpleTwoCategory [Finite M] [IsAlgClosed k] :
    IsFiniteSemisimpleTwoCategory (Space k M) k :=
  HigherFusion.isFiniteSemisimpleTwoCategory_of_equivalence (forget k M) isEquivalence_mapFunctor
    exists_equivalence_forget (GradedTwoVect.isFiniteSemisimpleTwoCategory k M)

end ShortProofs.GradedPaths

end
