import Canon.DerivedGeometry.QuotientPrestack
import Canon.DerivedGeometry.SchemePoints
import Canon.Lemmas.InfinityCat.ElementsBaseNaturality
import Canon.Lemmas.SatakeTheory.Existence.ElementFamilies

/-!
# Frames over the points of a quotient

Let a functor of groups `G` act on the functor of points of a scheme `W`.  A frame of a point `x` of
the quotient prestack is an element `h` of the group: it is a map from the point `h⁻¹x` of `W` to
`x`.  So the points with a frame are those of `W`, and those with `m + 1` frames the points of `W`
with `m` elements of the group, the frame `h i` corresponding to the map `(w, g) ↦ (g i) w` to `W`.

## Main definitions and results

* `SatakeTheory.frames A`: the frames.
* `SatakeTheory.actedPowers A m`: the points with `m` elements of the group.
* `SatakeTheory.framesToScheme`, `SatakeTheory.familiesToScheme`: the functors to the points of the
  schemes, with `SatakeTheory.full_faithful_surjective_framesToScheme` and
  `SatakeTheory.full_faithful_surjective_familiesToScheme`.
* `SatakeTheory.quotientAtlas`: the map from `W` to the quotient.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry

noncomputable section

namespace SatakeTheory

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} (A : ActedFunctor G)

/-- The frames of the points of a quotient. -/
def frames : (ClassicalPrestack.quotient A).obj ⥤ Type (u + 1) where
  obj a := ULift.{u + 1} (G.obj (ActedFunctor.QuotientPoint.base a))
  map {a b} f := ↾fun h => ⟨ActedFunctor.QuotientPoint.Hom.elem f *
    G.map (ActedFunctor.QuotientPoint.Hom.base f) h.down⟩
  map_id a := by
    ext h
    change (1 : G.obj (ActedFunctor.QuotientPoint.base a)) * G.map (𝟙 _) (ULift.down h) =
      ULift.down h
    simp
  map_comp {a b c} f g := by
    ext h
    change (ActedFunctor.QuotientPoint.Hom.elem g * G.map (ActedFunctor.QuotientPoint.Hom.base g)
        (ActedFunctor.QuotientPoint.Hom.elem f)) *
          G.map (ActedFunctor.QuotientPoint.Hom.base f ≫ ActedFunctor.QuotientPoint.Hom.base g)
            (ULift.down h) =
      ActedFunctor.QuotientPoint.Hom.elem g * G.map (ActedFunctor.QuotientPoint.Hom.base g)
        (ActedFunctor.QuotientPoint.Hom.elem f * G.map (ActedFunctor.QuotientPoint.Hom.base f)
          (ULift.down h))
    simp [mul_assoc]

variable {A} in
/-- The point that a frame starts from is kept by maps. -/
theorem map_act_inv {a b : ActedFunctor.QuotientPoint A} (f : a ⟶ b) (h : G.obj a.base) :
    A.space.map f.base (A.act _ h⁻¹ a.point) =
      A.act _ (f.elem * G.map f.base h)⁻¹ b.point := by
  have e : ∀ (g g' : G.obj b.base) (x : A.space.obj b.base),
      A.act _ g (A.act _ g' x) = A.act _ (g * g') x := fun g g' x => by rw [map_mul]; rfl
  rw [A.natural, ← f.act_map, e, map_inv, mul_inv_rev, inv_mul_cancel_right]

variable {A} in
/-- The quotient of two frames is kept by maps. -/
theorem map_inv_mul {a b : ActedFunctor.QuotientPoint A} (f : a ⟶ b) (h h' : G.obj a.base) :
    G.map f.base (h⁻¹ * h') = (f.elem * G.map f.base h)⁻¹ * (f.elem * G.map f.base h') := by
  rw [map_mul, map_inv, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- The points with `m` elements of the group. -/
def actedPowers (m : ℕ) : CommAlgCat.{u} k ⥤ Type u where
  obj R := A.space.obj R × (Fin m → G.obj R)
  map f := ↾fun x => (A.space.map f x.1, fun i => G.map f (x.2 i))
  map_id R := by
    ext x
    · exact Functor.map_id_apply A.space R x.1
    · rename_i i
      exact Functor.map_id_apply G R (x.2 i)
  map_comp f g := by
    ext x
    · exact Functor.map_comp_apply A.space f g x.1
    · rename_i i
      exact Functor.map_comp_apply G f g (x.2 i)

variable {A} {W : Over (Spec (CommRingCat.of k))}
  (θ : A.space ≅ (Scheme.schemePoints (CommRingCat.of k)).obj W)

/-- A frame `h` of `x` gives the point `h⁻¹x`. -/
def framesToScheme :
    (frames A).Elements ⥤ ((Scheme.schemePoints (CommRingCat.of k)).obj W).Elements where
  obj z := ⟨z.1.base, θ.hom.app _ (A.act _ z.2.down⁻¹ z.1.point)⟩
  map {z w} χ := ⟨χ.1.base, (NatTrans.naturality_apply θ.hom _ _).symm.trans
    (congrArg (θ.hom.app _) ((map_act_inv χ.1 z.2.down).trans
      (congrArg (fun g => A.act _ g⁻¹ w.1.point) (congrArg ULift.down χ.2))))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A map of points of the quotient that keeps one frame is determined by its map of algebras. -/
theorem hom_ext_of_frame {a b : ActedFunctor.QuotientPoint A} {f f' : a ⟶ b}
    (h : f.base = f'.base) {g : G.obj a.base}
    (hg : f.elem * G.map f.base g = f'.elem * G.map f'.base g) : f = f' := by
  obtain ⟨φ, γ, hγ⟩ := f
  obtain ⟨φ', γ', hγ'⟩ := f'
  obtain rfl : φ = φ' := h
  obtain rfl : γ = γ' := mul_right_cancel hg
  rfl

/-- Points with frames that start from the same point are related by a map. -/
theorem exists_hom_of_frame {a b : ActedFunctor.QuotientPoint A} (φ : a.base ⟶ b.base)
    (g : G.obj a.base) (g' : G.obj b.base)
    (h : A.space.map φ (A.act _ g⁻¹ a.point) = A.act _ g'⁻¹ b.point) :
    ∃ f : a ⟶ b, f.base = φ ∧ f.elem = g' * (G.map φ g)⁻¹ := by
  have e : ∀ (g g' : G.obj b.base) (x : A.space.obj b.base),
      A.act _ g (A.act _ g' x) = A.act _ (g * g') x := fun g g' x => by rw [map_mul]; rfl
  refine ⟨⟨φ, g' * (G.map φ g)⁻¹, ?_⟩, rfl, rfl⟩
  rw [A.natural, map_inv] at h
  rw [← e, h, e, mul_inv_cancel, map_one]
  rfl

/-- The points with a frame are those of the scheme. -/
theorem full_faithful_surjective_framesToScheme :
    (framesToScheme θ).Full ∧ (framesToScheme θ).Faithful ∧
      Function.Surjective (framesToScheme θ).obj := by
  have hinj : ∀ R, Function.Injective (θ.hom.app R) := fun R =>
    ((isIso_iff_bijective (θ.hom.app R)).1 inferInstance).1
  refine ⟨⟨fun {z w} χ => ?_⟩, ⟨fun {z w χ χ'} h => CategoryOfElements.ext _ _ _ ?_⟩,
    fun ⟨R, x⟩ => ?_⟩
  · obtain ⟨f, hf, hf'⟩ := exists_hom_of_frame (A := A) (a := z.1) (b := w.1) χ.1 z.2.down w.2.down
      (hinj _ ((NatTrans.naturality_apply θ.hom _ _).trans χ.2))
    refine ⟨⟨f, ULift.ext _ _ ?_⟩, CategoryOfElements.ext _ _ _ hf⟩
    change f.elem * G.map f.base z.2.down = w.2.down
    rw [hf', hf, inv_mul_cancel_right]
  · exact hom_ext_of_frame (A := A) (congrArg Subtype.val h)
      ((congrArg ULift.down χ.2).trans (congrArg ULift.down χ'.2).symm)
  · refine ⟨⟨(⟨R, θ.inv.app R x⟩ : ActedFunctor.QuotientPoint A), ⟨(1 : G.obj R)⟩⟩,
      Sigma.ext rfl (heq_of_eq ?_)⟩
    change θ.hom.app R (A.act R (1 : G.obj R)⁻¹ (θ.inv.app R x)) = x
    rw [inv_one, map_one]
    exact ConcreteCategory.congr_hom (θ.inv_hom_id_app R) x

theorem framesToScheme_π : framesToScheme θ ⋙ CategoryOfElements.π _ =
    CategoryOfElements.π (frames A) ⋙ (ClassicalPrestack.quotient A).p := rfl

variable {m : ℕ} {Y : Over (Spec (CommRingCat.of k))}
  (ψ : actedPowers A m ≅ (Scheme.schemePoints (CommRingCat.of k)).obj Y)

/-- Frames `h` of `x` give the point `(h 0)⁻¹x` with the elements `(h i)⁻¹(h 0)` of the group. -/
def familiesToScheme : (elementFamilies (frames A) (Fin (m + 1))).Elements ⥤
    ((Scheme.schemePoints (CommRingCat.of k)).obj Y).Elements where
  obj z := ⟨z.1.base, ψ.hom.app _ (A.act _ (z.2 0).down⁻¹ z.1.point, fun i =>
    (z.2 i.succ).down⁻¹ * (z.2 0).down)⟩
  map {z w} χ := ⟨χ.1.base, by
    have h : ∀ i, χ.1.elem * G.map χ.1.base (z.2 i).down = (w.2 i).down := fun i =>
      congrArg ULift.down (congrFun χ.2 i)
    refine (NatTrans.naturality_apply ψ.hom _ _).symm.trans
      (congrArg (ψ.hom.app _) (Prod.ext ?_ (funext fun i => ?_)))
    · exact (map_act_inv χ.1 _).trans (congrArg (fun g => A.act _ g⁻¹ w.1.point) (h 0))
    · exact (map_inv_mul χ.1 _ _).trans (congrArg₂ (fun g g' => g⁻¹ * g') (h i.succ) (h 0))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem familiesToScheme_π : familiesToScheme ψ ⋙ CategoryOfElements.π _ =
    CategoryOfElements.π (elementFamilies (frames A) (Fin (m + 1))) ⋙
      (ClassicalPrestack.quotient A).p := rfl

/-- A frame is determined by its quotient with another one. -/
theorem mul_map_eq_of_map_inv_mul {R S : CommAlgCat.{u} k} (φ : R ⟶ S) {g g₀ : G.obj R}
    {g' g₀' : G.obj S} (h : G.map φ (g⁻¹ * g₀) = g'⁻¹ * g₀') :
    g₀' * (G.map φ g₀)⁻¹ * G.map φ g = g' := by
  rw [map_mul, map_inv] at h
  rw [mul_assoc, ← mul_inv_cancel_left g' g₀', ← h]
  group

/-- The points with frames are those of the scheme. -/
theorem full_faithful_surjective_familiesToScheme :
    (familiesToScheme ψ).Full ∧ (familiesToScheme ψ).Faithful ∧
      Function.Surjective (familiesToScheme ψ).obj := by
  have hinj : ∀ R, Function.Injective (ψ.hom.app R) := fun R =>
    ((isIso_iff_bijective (ψ.hom.app R)).1 inferInstance).1
  refine ⟨⟨fun {z w} χ => ?_⟩, ⟨fun {z w χ χ'} h => CategoryOfElements.ext _ _ _ ?_⟩,
    fun ⟨R, x⟩ => ?_⟩
  · have h := hinj _ ((NatTrans.naturality_apply ψ.hom _ _).trans χ.2)
    obtain ⟨f, hf, hf'⟩ := exists_hom_of_frame (A := A) (a := z.1) (b := w.1) χ.1 (z.2 0).down
      (w.2 0).down (congrArg Prod.fst h)
    refine ⟨⟨f, funext fun i => ULift.ext _ _ ?_⟩, CategoryOfElements.ext _ _ _ hf⟩
    change f.elem * G.map f.base (z.2 i).down = (w.2 i).down
    rw [hf', hf]
    induction i using Fin.cases with
    | zero => rw [inv_mul_cancel_right]
    | succ i => exact mul_map_eq_of_map_inv_mul χ.1 (congrFun (congrArg Prod.snd h) i)
  · exact hom_ext_of_frame (A := A) (congrArg Subtype.val h)
      ((congrArg ULift.down (congrFun χ.2 0)).trans (congrArg ULift.down (congrFun χ'.2 0)).symm)
  · let y := ψ.inv.app R x
    refine ⟨⟨(⟨R, y.1⟩ : ActedFunctor.QuotientPoint A),
      Fin.cons ⟨(1 : G.obj R)⟩ fun i => ⟨(y.2 i)⁻¹⟩⟩, Sigma.ext rfl (heq_of_eq ?_)⟩
    refine Eq.trans (congrArg (ψ.hom.app R) (Prod.ext (?_ : A.act R (1 : G.obj R)⁻¹ y.1 = y.1)
      (funext fun i => (?_ : (y.2 i)⁻¹⁻¹ * (1 : G.obj R) = y.2 i))))
        (ConcreteCategory.congr_hom (ψ.inv_hom_id_app R) x)
    · rw [inv_one, map_one]
      rfl
    · rw [inv_inv, mul_one]

/-- A member of a family of frames gives the point to which its element of the group moves the
first one. -/
theorem mapElements_member_framesToScheme (i : Fin (m + 1)) (a : Y ⟶ W)
    (ha : ∀ (R : CommAlgCat.{u} k) (x : A.space.obj R) (g : Fin m → G.obj R),
      ((Scheme.schemePoints (CommRingCat.of k)).map a).app R (ψ.hom.app R (x, g)) =
        θ.hom.app R (A.act R ((Fin.cons 1 g : Fin (m + 1) → G.obj R) i) x)) :
    NatTrans.mapElements (elementFamilies.member (frames A) i) ⋙ framesToScheme θ =
      familiesToScheme ψ ⋙
        CategoryOfElements.map ((Scheme.schemePoints (CommRingCat.of k)).map a) := by
  refine InfinityCat.elementsFunctor_ext rfl fun z => Sigma.ext rfl (heq_of_eq ?_)
  refine Eq.trans (congrArg (θ.hom.app z.1.base) ?_) (ha z.1.base _ _).symm
  have e : ∀ (g g' : G.obj z.1.base) (x : A.space.obj z.1.base),
      A.act _ g (A.act _ g' x) = A.act _ (g * g') x := fun g g' x => by rw [map_mul]; rfl
  refine Eq.trans (congrArg (fun g => A.act _ g z.1.point) ?_) (e _ _ _).symm
  induction i using Fin.cases with
  | zero => exact (one_mul _).symm
  | succ i => exact (mul_inv_cancel_right _ _).symm

/-- The map from the scheme to the quotient. -/
def quotientAtlas : (ClassicalPrestack.ofFunctor
      ((Scheme.schemePoints (CommRingCat.of k)).obj W)).toBasedCategory ⥤ᵇ
    (ClassicalPrestack.quotient A).toBasedCategory where
  obj z := (⟨z.1, θ.inv.app z.1 z.2⟩ : ActedFunctor.QuotientPoint A)
  map {z w} f := (⟨f.1, 1, by
    rw [map_one]
    exact (NatTrans.naturality_apply θ.inv f.1 z.2).symm.trans (congrArg (θ.inv.app w.1) f.2)⟩ :
      ActedFunctor.QuotientPoint.Hom _ _)
  map_id z := rfl
  map_comp {_ _ c} f g := ActedFunctor.QuotientPoint.Hom.ext rfl (by
    change (1 : G.obj c.1) = 1 * G.map g.1 1
    rw [map_one, one_mul])
  w := rfl

/-- The trivial frame of a point of the scheme. -/
def trivialFrame :
    ((Scheme.schemePoints (CommRingCat.of k)).obj W).Elements ⥤ (frames A).Elements where
  obj z := ⟨(quotientAtlas θ).obj z, ⟨(1 : G.obj z.1)⟩⟩
  map {z w} f := ⟨(quotientAtlas θ).map f, ULift.ext _ _ (by
    change (1 : G.obj w.1) * G.map f.1 (1 : G.obj z.1) = 1
    rw [map_one, one_mul])⟩
  map_id z := CategoryOfElements.ext _ _ _ ((quotientAtlas θ).map_id z)
  map_comp f g := CategoryOfElements.ext _ _ _ ((quotientAtlas θ).map_comp f g)

/-- The point from which the trivial frame starts. -/
theorem trivialFrame_framesToScheme : trivialFrame θ ⋙ framesToScheme θ = 𝟭 _ := by
  refine InfinityCat.elementsFunctor_ext rfl fun z => Sigma.ext rfl (heq_of_eq ?_)
  change θ.hom.app z.1 (A.act z.1 (1 : G.obj z.1)⁻¹ (θ.inv.app z.1 z.2)) = z.2
  rw [inv_one, map_one]
  exact ConcreteCategory.congr_hom (θ.inv_hom_id_app z.1) z.2

end SatakeTheory

end
