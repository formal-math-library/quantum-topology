import Canon.Lemmas.DerivedGeometry.IndProper.StrictSquares
import Canon.Lemmas.LanglandsTheory.Hecke.SegalJoin.Cylinder

/-!
# Strict base change of fibre products by paths

Let a cospan of prestacks have a map to another one that is a strict base change on one leg and a
left fibration on points.  Then a space over the second cospan that is its fibre product by paths
gives, by strict base change along the other leg, the fibre product by paths of the first cospan.

## Main results

* `SatakeTheory.exists_trivialFibration_fibreProduct`: fibre products along a strict base change.
* `SatakeTheory.isPointwiseEquivalence_of_cube`: the cube.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral

noncomputable section

namespace SatakeTheory

variable {k : Type u} [CommRing k]

/-- Two maps with a path between their images give a map to the fibre product. -/
theorem exists_map_of_path {A B C D : Prestack k} {p : B ⟶ C} {r : D ⟶ C} (x : A ⟶ B) (y : A ⟶ D)
    (G : A.points ⊗ Δ[1] ⟶ C.points) (hG : G ≫ C.proj = fst _ _ ≫ A.proj)
    (h₀ : ι₀ ≫ G = Hom.points (x ≫ p)) (h₁ : ι₁ ≫ G = Hom.points (y ≫ r)) :
    ∃ φ : A ⟶ fibreProduct p r, φ ≫ fibreProduct.fst _ _ = x ∧ φ ≫ fibreProduct.snd _ _ = y ∧
      Hom.points φ ▷ Δ[1] ≫ InfinityCat.pathFibreProduct.homotopy p.hom r.hom = G :=
  ⟨ObjectProperty.homMk (InfinityCat.pathFibreProduct.ofPath x.hom y.hom G hG h₀ h₁),
    ObjectProperty.hom_ext _ (InfinityCat.pathFibreProduct.ofPath_fst _ _ _ hG h₀ h₁),
    ObjectProperty.hom_ext _ (InfinityCat.pathFibreProduct.ofPath_snd _ _ _ hG h₀ h₁),
    InfinityCat.pathFibreProduct.ofPath_homotopy _ _ _ hG h₀ h₁⟩

/-- The strict base change of a pointwise equivalence along a left fibration is one. -/
theorem isPointwiseEquivalence_baseChange {A B A' B' : Prestack k} {φ : A ⟶ B}
    (hφ : IsPointwiseEquivalence φ) {φ' : A' ⟶ B'} {a : A' ⟶ A} {b : B' ⟶ B}
    (hb : leftFibrations b.hom.left)
    (sq : IsPullback a.hom.left φ'.hom.left φ.hom.left b.hom.left) : IsPointwiseEquivalence φ' := by
  have h := (isPointwiseEquivalence_lift_left hb sq.flip
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w.symm))).comp
      (isPointwiseEquivalence_of_rlp (hφ.rlp_monomorphisms_fst b))
  rwa [fibreProduct.lift_fst] at h

variable {B C D B' C' D' : Prestack k} {p : B ⟶ C} {r : D ⟶ C}
  {b : B' ⟶ B} {c : C' ⟶ C} {d : D' ⟶ D} {p' : B' ⟶ C'} {r' : D' ⟶ C'}
  (hr : r' ≫ c = d ≫ r) (hc : leftFibrations c.hom.left)
  (sq : IsPullback b.hom.left p'.hom.left p.hom.left c.hom.left)

include hr hc sq in
/-- **Fibre products by paths along a strict base change** are trivially fibred over those with the
composite leg. -/
theorem exists_trivialFibration_fibreProduct :
    ∃ M : fibreProduct p' r' ⟶ fibreProduct p (d ≫ r),
      M ≫ fibreProduct.fst _ _ = fibreProduct.fst _ _ ≫ b ∧
      M ≫ fibreProduct.snd _ _ = fibreProduct.snd _ _ ∧
      Hom.points M ▷ Δ[1] ≫ InfinityCat.pathFibreProduct.homotopy p.hom (d ≫ r).hom =
        InfinityCat.pathFibreProduct.homotopy p'.hom r'.hom ≫ Hom.points c ∧
      (MorphismProperty.monomorphisms SSet.{u + 1}).rlp M.hom.left := by
  obtain ⟨M, h₁, h₂, h₃⟩ := LanglandsTheory.Hecke.exists_fibreProduct_conj (f := p') (g := r')
    (f' := p) (g' := d ≫ r) b (𝟙 D') c (ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w))
    (by rw [Category.id_comp, hr])
  rw [Category.comp_id] at h₂
  refine ⟨M, h₁, h₂, h₃, ?_⟩
  have e₁ : M.hom.left ≫ (fibreProduct.fst p (d ≫ r)).hom.left =
      (fibreProduct.fst p' r').hom.left ≫ b.hom.left := fibreProduct.left_congr h₁
  have e₂ : M.hom.left ≫ (fibreProduct.snd p (d ≫ r)).hom.left =
      (fibreProduct.snd p' r').hom.left := fibreProduct.left_congr h₂
  have e₃ : M.hom.left ≫ fibreProduct.path p (d ≫ r) =
      fibreProduct.path p' r' ≫ VerticalPath.map c.hom.left (Over.w c.hom) := by
    refine VerticalPath.hom_ext _ ?_
    rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, VerticalPath.map_ev]
    refine Eq.trans ?_ (h₃.trans ?_)
    · exact congrArg (_ ≫ ·) rfl
    · exact Category.assoc _ _ _
  intro S T i hi
  refine ⟨fun {top bot} cs => ?_⟩
  let γ₀ := bot ≫ fibreProduct.path p (d ≫ r)
  let u₀ := bot ≫ (fibreProduct.snd p (d ≫ r)).hom.left
  have hγ : γ₀ ≫ VerticalPath.target C.obj.hom = (u₀ ≫ r'.hom.left) ≫ c.hom.left := by
    simp only [γ₀, u₀, Category.assoc, fibreProduct.path_target]
    exact congrArg (fun m => bot ≫ (fibreProduct.snd p (d ≫ r)).hom.left ≫ m)
      (fibreProduct.left_congr hr).symm
  have := VerticalPath.rlp_monomorphisms_map_target c.hom.left (Over.w c.hom) C'.2 C.2 hc i hi
  have cs' : CommSq (top ≫ fibreProduct.path p' r') i
      (pullback.lift (VerticalPath.map c.hom.left (Over.w c.hom)) (VerticalPath.target C'.obj.hom)
        (VerticalPath.map_target _ _)) (pullback.lift γ₀ (u₀ ≫ r'.hom.left) hγ) := ⟨by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, γ₀, ← e₃, reassoc_of% cs.w]
    · simp only [Category.assoc, pullback.lift_snd, u₀, ← reassoc_of% cs.w, reassoc_of% e₂,
        fibreProduct.path_target]⟩
  have hm : cs'.lift ≫ VerticalPath.map c.hom.left (Over.w c.hom) = γ₀ := by
    simpa only [Category.assoc, pullback.lift_fst] using cs'.fac_right =≫ pullback.fst _ _
  have ht : cs'.lift ≫ VerticalPath.target C'.obj.hom = u₀ ≫ r'.hom.left := by
    simpa only [Category.assoc, pullback.lift_snd] using cs'.fac_right =≫ pullback.snd _ _
  have hs : (bot ≫ (fibreProduct.fst p (d ≫ r)).hom.left) ≫ p.hom.left =
      (cs'.lift ≫ VerticalPath.source C'.obj.hom) ≫ c.hom.left := by
    rw [Category.assoc, Category.assoc, ← VerticalPath.map_source _ (Over.w c.hom),
      reassoc_of% hm, ← fibreProduct.path_source]
    exact (Category.assoc _ _ _).symm
  let x := sq.lift _ _ hs
  obtain ⟨φ, h₁', h₂', h₃'⟩ := fibreProduct.exists_liftLeft p' r' x u₀ cs'.lift
    (by
      rw [← Over.w p'.hom, ← Category.assoc, sq.lift_snd, Category.assoc, VerticalPath.source_comp,
        ← VerticalPath.target_comp, ← Category.assoc, ht, Category.assoc, Over.w r'.hom])
    (sq.lift_snd _ _ _).symm ht
  refine ⟨⟨⟨φ, fibreProduct.hom_ext_left (sq.hom_ext ?_ ?_) ?_ ?_,
    fibreProduct.hom_ext_left ?_ ?_ ?_⟩⟩⟩
  · rw [Category.assoc, Category.assoc, Category.assoc, reassoc_of% h₁', sq.lift_fst,
      ← reassoc_of% cs.w, e₁]
  · rw [Category.assoc, Category.assoc, Category.assoc, reassoc_of% h₁', sq.lift_snd,
      cs'.fac_left_assoc, Category.assoc, fibreProduct.path_source]
  · rw [Category.assoc, h₂', ← reassoc_of% cs.w, e₂]
  · rw [Category.assoc, h₃', cs'.fac_left]
  · rw [Category.assoc, e₁, reassoc_of% h₁', sq.lift_fst]
  · rw [Category.assoc, e₂, h₂']
  · rw [Category.assoc, e₃, reassoc_of% h₃', hm]

variable {A A' : Prestack k} {φ : A ⟶ fibreProduct p r} {φ' : A' ⟶ fibreProduct p' r'} {a : A' ⟶ A}

include hr hc sq in
/-- **The cube**: strict base change of a fibre product by paths. -/
theorem isPointwiseEquivalence_of_cube (hφ : IsPointwiseEquivalence φ)
    (hd : leftFibrations d.hom.left)
    (sqA : IsPullback a.hom.left (φ' ≫ fibreProduct.snd p' r').hom.left
      (φ ≫ fibreProduct.snd p r).hom.left d.hom.left)
    (h₁ : φ' ≫ fibreProduct.fst p' r' ≫ b = a ≫ φ ≫ fibreProduct.fst p r)
    (h₃ : Hom.points φ' ▷ Δ[1] ≫ InfinityCat.pathFibreProduct.homotopy p'.hom r'.hom ≫
        Hom.points c = Hom.points a ▷ Δ[1] ≫ Hom.points φ ▷ Δ[1] ≫
          InfinityCat.pathFibreProduct.homotopy p.hom r.hom) :
    IsPointwiseEquivalence φ' := by
  obtain ⟨M, m₁, m₂, m₃, hM⟩ := exists_trivialFibration_fibreProduct hr hc sq
  have hsq := fibreProduct.isPullback_mapRight_snd p r d
  let R : fibreProduct p (d ≫ r) ⟶ fibreProduct p r := fibreProduct.mapRight p d rfl
  have hR : leftFibrations R.hom.left := MorphismProperty.of_isPullback
    (P := leftHornInclusions.rlp) hsq.flip hd
  have e : (φ' ≫ M) ≫ R = a ≫ φ := by
    refine LanglandsTheory.Hecke.fibreProduct_points_hom_ext ?_ ?_ ?_
    · rw [Category.assoc, Category.assoc, fibreProduct.mapRight_fst, m₁, h₁, Category.assoc]
    · rw [Category.assoc, Category.assoc, fibreProduct.mapRight_snd, reassoc_of% m₂, Category.assoc]
      exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext sqA.w.symm)
    · have hR' : Hom.points R ▷ Δ[1] ≫ InfinityCat.pathFibreProduct.homotopy p.hom r.hom =
          InfinityCat.pathFibreProduct.homotopy p.hom (d ≫ r).hom :=
        (comp_whiskerRight_assoc _ _ _ _).symm.trans (congrArg
          (fun m => m ▷ Δ[1] ≫ VerticalPath.ev C.obj.hom) (fibreProduct.mapRight_path d rfl))
      refine Eq.trans ?_ (h₃.trans (comp_whiskerRight_assoc _ _ _ _).symm)
      refine (congrArg (· ≫ _) (comp_whiskerRight (Hom.points (φ' ≫ M)) (Hom.points R) _)).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hR').trans ?_))
      refine (congrArg (· ≫ _) (comp_whiskerRight (Hom.points φ') (Hom.points M) _)).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) m₃))
  have sqA' : IsPullback a.hom.left (φ' ≫ M).hom.left φ.hom.left R.hom.left := by
    rw [← m₂] at sqA
    exact IsPullback.of_bot (v₂₁ := (fibreProduct.snd p (d ≫ r)).hom.left)
      (v₂₂ := (fibreProduct.snd p r).hom.left) (h₃₁ := d.hom.left) sqA
      (fibreProduct.left_congr e).symm hsq
  exact (isPointwiseEquivalence_of_rlp hM).of_comp_right
    (isPointwiseEquivalence_baseChange hφ hR sqA')

end SatakeTheory

end
