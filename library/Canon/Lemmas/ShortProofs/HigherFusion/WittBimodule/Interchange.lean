import Canon.Lemmas.ShortProofs.HigherFusion.WittBimodule.Average

/-!
# The interchange of endomorphisms of a 1-morphism and of the units

Both actions at a 1-morphism, compared with the interchange that defines them.
-/

universe w u

open CategoryTheory Bicategory MonoidalCategory HigherFusion LinearTwoCat

namespace ShortProofs.HigherFusion.WittBimodule

variable {k : Type w} [Field k] {ι : Type} (D : LinearGrayCat.{w, u} k ι) {i j l : ι}

/-- Equal data have inverse interchanges that are equal, up to transport. -/
theorem interchange_inv_heq {a a' c c' : D.hom i j} {b b' d d' : D.hom j l}
    {f : a ⟶ a'} {g : b ⟶ b'} {f' : c ⟶ c'} {g' : d ⟶ d'} (ha : a = c) (ha' : a' = c')
    (hb : b = d) (hb' : b' = d') (hf : HEq f f') (hg : HEq g g') :
    HEq (D.interchange f g).inv (D.interchange f' g').inv := by
  subst ha; subst ha'; subst hb; subst hb'
  obtain rfl := eq_of_heq hf; obtain rfl := eq_of_heq hg; rfl

/-- The inverse of `middle_interchange`. -/
theorem middle_interchange_inv {h : ι} (c : D.hom i j) {a a' : D.hom h i} {b b' : D.hom j l}
    (f : a ⟶ a') (g : b ⟶ b') :
    HEq (D.interchange (((D.right c).map a a').obj f) g).inv
      (D.interchange f (((D.left c).map b b').obj g)).inv :=
  LinearTwoCat.heq_iso_inv _ _ (D.tensor_assoc a c b) (D.tensor_assoc a' c b')
    (LinearTwoCat.heq_comp (D.tensor_assoc _ _ _) (D.tensor_assoc _ _ _) (D.tensor_assoc _ _ _)
      (heq_obj (D.tensor_assoc _ _ _) (D.tensor_assoc _ _ _) (D.right_tensor c b a a') f)
      (heq_obj (D.tensor_assoc _ _ _).symm (D.tensor_assoc _ _ _).symm
        (D.left_tensor a' c b b') g).symm)
    (LinearTwoCat.heq_comp (D.tensor_assoc _ _ _) (D.tensor_assoc _ _ _) (D.tensor_assoc _ _ _)
      (heq_obj (D.tensor_assoc _ _ _).symm (D.tensor_assoc _ _ _).symm
        (D.left_tensor a c b b') g).symm
      (heq_obj (D.tensor_assoc _ _ _) (D.tensor_assoc _ _ _) (D.right_tensor c b' a a') f))
    (D.middle_interchange c f g)

/-- The inverse of `left_interchange`. -/
theorem left_interchange_inv {h : ι} (c : D.hom h i) {a a' : D.hom i j} {b b' : D.hom j l}
    (f : a ⟶ a') (g : b ⟶ b') :
    HEq (((D.left c).map _ _).map (D.interchange f g).inv)
      (D.interchange (((D.left c).map a a').obj f) g).inv := by
  refine LinearTwoCat.heq_iso_inv (((D.left c).map _ _).mapIso (D.interchange f g)) _
    (D.tensor_assoc c a b).symm (D.tensor_assoc c a' b').symm ?_ ?_ (D.left_interchange c f g)
  · refine (heq_of_eq ((D.left c).map_comp _ _)).trans
      (LinearTwoCat.heq_comp (D.tensor_assoc _ _ _).symm (D.tensor_assoc _ _ _).symm
        (D.tensor_assoc _ _ _).symm
        (heq_obj (D.tensor_assoc _ _ _).symm (D.tensor_assoc _ _ _).symm
          (D.left_right c b a a') f)
        (heq_obj (D.tensor_assoc _ _ _).symm (D.tensor_assoc _ _ _).symm
          (D.left_tensor c a' b b') g))
  · refine (heq_of_eq ((D.left c).map_comp _ _)).trans
      (LinearTwoCat.heq_comp (D.tensor_assoc _ _ _).symm (D.tensor_assoc _ _ _).symm
        (D.tensor_assoc _ _ _).symm
        (heq_obj (D.tensor_assoc _ _ _).symm (D.tensor_assoc _ _ _).symm
          (D.left_tensor c a b b') g)
        (heq_obj (D.tensor_assoc _ _ _).symm (D.tensor_assoc _ _ _).symm
          (D.left_right c b' a a') f))

/-- The left action commutes with 2-morphisms between endomorphisms of the unit. -/
theorem legsComm_swapLeft {b b' : D.EndUnit j} (θ : b ⟶ b') {a a' : D.hom i j} (f : a ⟶ a') :
    LegsComm (D.swapLeft b f) (D.swapLeft b' f) ((D.actLeft a).map θ)
      ((D.actLeft a').map θ) := by
  have h := legsComm_interchangeRight D θ (id : D.hom i j → D.hom i j) id
    (fun s => D.tensor_unit s) (s := a) (t := a') f
  refine legsComm_of_heq rfl rfl ?_ HEq.rfl HEq.rfl HEq.rfl HEq.rfl ?_ ?_ HEq.rfl HEq.rfl h
  · exact (castHom_obj_heq _ _ _).trans (heq_obj (D.tensor_unit _) (D.tensor_unit _)
      (D.right_unit _ _) f)
  · exact (castSquare_hom_heq _ _ _ _).trans (castSquare_hom_heq _ _ _ _).symm
  · exact (castSquare_hom_heq _ _ _ _).trans (castSquare_hom_heq _ _ _ _).symm

/-- The left action of a composite 1-morphism. -/
theorem actLeft_map_heq {h : ι} (a : D.hom i j) (c : D.hom h i) {b b' : D.EndUnit j} (θ : b ⟶ b') :
    HEq ((D.actLeft (D.tensor c a)).map θ)
      (((D.left c).map a a).map ((D.actLeft a).map θ)) := by
  refine (castEnd_map_heq _ _).trans ?_
  refine HEq.trans ?_ ((D.left c).heq_map (D.tensor_unit a).symm (D.tensor_unit a).symm
    (castEnd_obj_heq _ _) (castEnd_obj_heq _ _) (castEnd_map_heq _ _)).symm
  exact (heq_functor_map (D.tensor_assoc _ _ _).symm (D.tensor_assoc _ _ _).symm
    (D.left_tensor c a _ _) θ).symm

end ShortProofs.HigherFusion.WittBimodule
