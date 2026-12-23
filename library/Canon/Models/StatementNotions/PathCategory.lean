/-
The A∞ category of paths in a space.
-/
import Canon.Lemmas.StatementNotions.AInfinityCategory.Existence

/-!
# Paths in a space

The chains on the spaces of maps from intervals to a topological space `T` form an A∞ `1`-category
whose objects are the points of `T`.  The maps whose first, or last, end is only asked to lie in a
given subset form a right, or left, module over it.

## Main definitions

* `PLBlob.PathCategory.paths P Q J`: the simplicial set of maps from `J` to `T` that send the first
  end to `P` and the last end to `Q`.
* `PLBlob.PathCategory.chains K P Q`: the chains on these simplicial sets.
* `PLBlob.PathCategory.comp`: the gluing of maps at a point.

## Main results

* `PLBlob.PathCategory.exists_category`, `PLBlob.PathCategory.exists_rightModule`,
  `PLBlob.PathCategory.exists_leftModule`.
-/

open CategoryTheory MonoidalCategory Set Simplicial Opposite
open ChainFactorization ChainFactorization.EilenbergZilber StatementNotions.ChainPairing

noncomputable section

namespace PLBlob.PathCategory

variable {T : Type} [TopologicalSpace T]

/-- The simplicial set of maps from an interval to `T` that send the first end to `P` and the last
end to `Q`: its `n`-simplices are the continuous families of such maps over the standard
`n`-simplex. -/
def paths (P Q : Set T) (J : OneBall) : SSet.{0} where
  obj n := {γ : C(stdSimplex ℝ (Fin (n.unop.len + 1)) × J.carrier, T) //
    ∀ p, γ (p, J.first) ∈ P ∧ γ (p, J.last) ∈ Q}
  map θ := ↾fun γ => ⟨γ.1.comp ((ContinuousMap.mk _
    (stdSimplex.continuous_map θ.unop.toOrderHom)).prodMap (.id _)), fun _ => γ.2 _⟩
  map_id n := by
    ext γ z
    change γ.1 (stdSimplex.map id z.1, z.2) = γ.1 (z.1, z.2)
    rw [stdSimplex.map_id_apply]
  map_comp θ η := by
    ext γ z
    change γ.1 (stdSimplex.map (θ.unop.toOrderHom ∘ η.unop.toOrderHom) z.1, z.2) =
      γ.1 (stdSimplex.map θ.unop.toOrderHom (stdSimplex.map η.unop.toOrderHom z.1), z.2)
    rw [stdSimplex.map_comp_apply]

/-- The continuous maps of intervals that preserve the ends. -/
abbrev EndMap (J J' : OneBall) : Type :=
  {f : C(J.carrier, J'.carrier) // f J.first = J'.first ∧ f J.last = J'.last}

/-- Maps of intervals that preserve the ends act on the maps to `T`. -/
def reparam (P Q : Set T) {J J' : OneBall} (f : EndMap J' J) : paths P Q J ⟶ paths P Q J' where
  app n := ↾fun γ => ⟨γ.1.comp ((ContinuousMap.id _).prodMap f.1), fun p =>
    ⟨(congrArg (fun t => γ.1 (p, t) ∈ P) f.2.1).mpr (γ.2 p).1,
      (congrArg (fun t => γ.1 (p, t) ∈ Q) f.2.2).mpr (γ.2 p).2⟩⟩

/-- The inverse of a homeomorphism of intervals. -/
def inverse {J J' : OneBall} (f : J ⟶ J') : EndMap J' J :=
  ⟨⟨f.1.symm, f.1.symm.isPL.continuous⟩,
    (congrArg f.1.symm (OneBall.map_first f)).symm.trans (f.1.symm_apply_apply _),
    (congrArg f.1.symm (OneBall.map_last f)).symm.trans (f.1.symm_apply_apply _)⟩

/-- Homeomorphisms of intervals act on maps. -/
def pathFunctor (P Q : Set T) : OneBall ⥤ SSet.{0} where
  obj := paths P Q
  map f := reparam P Q (inverse f)

section Glue

variable {U : Type} [TopologicalSpace U] {a b c : ℝ} (hab : a < b) (hbc : b < c)
  (γ : C(U × (OneBall.mk hab).carrier, T)) (δ : C(U × (OneBall.mk hbc).carrier, T))
  (h : ∀ u, γ (u, (OneBall.mk hab).last) = δ (u, (OneBall.mk hbc).first))

/-- Two maps on adjacent intervals that agree at the common point `b`, as one map. -/
def glue : C(U × (OneBall.mk (hab.trans hbc)).carrier, T) where
  toFun z := if (z.2 : ℝ) ≤ b then γ (z.1, projIcc a b hab.le z.2)
    else δ (z.1, projIcc b c hbc.le z.2)
  continuous_toFun := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) fun z hz => ?_
    rw [hz, projIcc_right, projIcc_left]
    exact h z.1

theorem glue_of_le {u : U} {t : (OneBall.mk (hab.trans hbc)).carrier} (ht : (t : ℝ) ≤ b) :
    glue hab hbc γ δ h (u, t) = γ (u, ⟨t, t.2.1, ht⟩) :=
  (if_pos ht).trans (congrArg (fun s => γ (u, s)) (projIcc_of_mem hab.le ⟨t.2.1, ht⟩))

theorem glue_of_ge {u : U} {t : (OneBall.mk (hab.trans hbc)).carrier} (ht : b ≤ t) :
    glue hab hbc γ δ h (u, t) = δ (u, ⟨t, ht, t.2.2⟩) := by
  obtain ht' | ht' := ht.eq_or_lt
  · obtain rfl : t = ⟨b, hab.le, hbc.le⟩ := Subtype.ext ht'.symm
    exact (glue_of_le hab hbc γ δ h le_rfl).trans (h u)
  · exact (if_neg ht'.not_ge).trans
      (congrArg (fun s => δ (u, s)) (projIcc_of_mem hbc.le ⟨ht, t.2.2⟩))

/-- Maps on the whole interval agree if they agree on both parts. -/
theorem glue_ext {f g : C(U × (OneBall.mk (hab.trans hbc)).carrier, T)}
    (hf : ∀ u (t : Icc a b), f (u, ⟨t, t.2.1, t.2.2.trans hbc.le⟩) =
      g (u, ⟨t, t.2.1, t.2.2.trans hbc.le⟩))
    (hg : ∀ u (t : Icc b c), f (u, ⟨t, hab.le.trans t.2.1, t.2.2⟩) =
      g (u, ⟨t, hab.le.trans t.2.1, t.2.2⟩)) : f = g :=
  ContinuousMap.ext fun ⟨u, t⟩ => (le_total (t : ℝ) b).elim (fun ht => hf u ⟨t, t.2.1, ht⟩)
    fun ht => hg u ⟨t, ht, t.2.2⟩

end Glue

section Concat

variable (P : Set T) (y : T) (Q : Set T) {a b c : ℝ} (hab : a < b) (hbc : b < c)

/-- The gluing of maps that meet at the point `y`. -/
def concat (n : ℕ) (γ : (paths P {y} (.mk hab)) _⦋n⦌) (δ : (paths {y} Q (.mk hbc)) _⦋n⦌) :
    (paths P Q (.mk (hab.trans hbc))) _⦋n⦌ :=
  have h := fun p => (γ.2 p).2.trans (δ.2 p).1.symm
  ⟨glue hab hbc γ.1 δ.1 h, fun p =>
    ⟨(congrArg (· ∈ P) (glue_of_le hab hbc γ.1 δ.1 h hab.le)).mpr (γ.2 p).1,
      (congrArg (· ∈ Q) (glue_of_ge hab hbc γ.1 δ.1 h hbc.le)).mpr (δ.2 p).2⟩⟩

variable {P y Q} {n : ℕ} (γ : (paths P {y} (.mk hab)) _⦋n⦌) (δ : (paths {y} Q (.mk hbc)) _⦋n⦌)

theorem concat_of_le {p : stdSimplex ℝ (Fin (n + 1))} {t : (OneBall.mk (hab.trans hbc)).carrier}
    (ht : (t : ℝ) ≤ b) : (concat P y Q hab hbc n γ δ).1 (p, t) = γ.1 (p, ⟨t, t.2.1, ht⟩) :=
  glue_of_le hab hbc γ.1 δ.1 (fun p => (γ.2 p).2.trans (δ.2 p).1.symm) ht

theorem concat_of_ge {p : stdSimplex ℝ (Fin (n + 1))} {t : (OneBall.mk (hab.trans hbc)).carrier}
    (ht : b ≤ t) : (concat P y Q hab hbc n γ δ).1 (p, t) = δ.1 (p, ⟨t, ht, t.2.2⟩) :=
  glue_of_ge hab hbc γ.1 δ.1 (fun p => (γ.2 p).2.trans (δ.2 p).1.symm) ht

theorem concat_map {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    (paths P Q _).map θ.op (concat P y Q hab hbc n γ δ) =
      concat P y Q hab hbc m ((paths P {y} _).map θ.op γ) ((paths {y} Q _).map θ.op δ) :=
  rfl

theorem concat_assoc {z : T} {d : ℝ} (hcd : c < d) (δ : (paths {y} {z} (.mk hbc)) _⦋n⦌)
    (ε : (paths {z} Q (.mk hcd)) _⦋n⦌) :
    concat P z Q (hab.trans hbc) hcd n (concat P y {z} hab hbc n γ δ) ε =
      concat P y Q hab (hbc.trans hcd) n γ (concat {y} z Q hbc hcd n δ ε) := by
  refine Subtype.ext (ContinuousMap.ext fun ⟨p, t⟩ => ?_)
  obtain ht | ht := le_total (t : ℝ) b
  · exact (concat_of_le (hab.trans hbc) hcd _ ε (ht.trans hbc.le)).trans
      ((concat_of_le hab hbc γ δ ht).trans (concat_of_le hab (hbc.trans hcd) γ _ ht).symm)
  · refine Eq.trans ?_ (concat_of_ge hab (hbc.trans hcd) γ _ ht).symm
    obtain ht' | ht' := le_total (t : ℝ) c
    · exact (concat_of_le (hab.trans hbc) hcd _ ε ht').trans ((concat_of_ge hab hbc γ δ ht).trans
        (concat_of_le hbc hcd δ ε (t := ⟨t, ht, t.2.2⟩) ht').symm)
    · exact (concat_of_ge (hab.trans hbc) hcd _ ε ht').trans
        (concat_of_ge hbc hcd δ ε (t := ⟨t, ht, t.2.2⟩) ht').symm

end Concat

variable (K : Type) [CommRing K]

/-- The chains on the maps from intervals to `T`. -/
def chains (P Q : Set T) : OneBall ⥤ ChainComplex (ModuleCat.{0} K) ℕ :=
  pathFunctor P Q ⋙ (SSet.chainComplexFunctor _).obj (ModuleCat.of K K)

/-- Maps of intervals that preserve the ends act on chains. -/
def chainsMap (P Q : Set T) {J J' : OneBall} (f : EndMap J J') :
    (chains K P Q).obj J' ⟶ (chains K P Q).obj J :=
  SSet.chainComplexMap (reparam P Q f) (ModuleCat.of K K)

/-- The composite of maps that preserve the ends. -/
def EndMap.comp {J J' J'' : OneBall} (g : EndMap J' J'') (f : EndMap J J') : EndMap J J'' :=
  ⟨g.1.comp f.1, (congrArg g.1 f.2.1).trans g.2.1, (congrArg g.1 f.2.2).trans g.2.2⟩

theorem chainsMap_comp (P Q : Set T) {J J' J'' : OneBall} (g : EndMap J' J'') (f : EndMap J J') :
    chainsMap K P Q g ≫ chainsMap K P Q f = chainsMap K P Q (g.comp f) :=
  (((SSet.chainComplexFunctor _).obj (ModuleCat.of K K)).map_comp
    (reparam P Q g) (reparam P Q f)).symm

/-- The gluing of chains. -/
def comp (P : Set T) (y : T) (Q : Set T) :
    GluingMap (chains K P {y}) (chains K {y} Q) (chains K P Q) := fun _ _ _ hab hbc =>
  ezHom K (concat P y Q hab hbc) fun θ γ δ => concat_map hab hbc γ δ θ

theorem comp_assoc (P : Set T) (y z : T) (Q : Set T) {a b c d : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) : comp K P y {z} hab hbc ▷ _ ≫ comp K P z Q (hab.trans hbc) hcd =
      (α_ _ _ _).hom ≫ _ ◁ comp K {y} z Q hbc hcd ≫ comp K P y Q hab (hbc.trans hcd) :=
  ezHom_assoc K _ _ _ _ _ _ _ _ fun _ γ δ ε => concat_assoc hab hbc γ hcd δ ε

/-- Gluing commutes with homeomorphisms. -/
theorem comp_natural (P : Set T) (y : T) (Q : Set T) : GluingMap.IsNatural (comp K P y Q) := by
  intro a b c a' b' c' hab hbc hab' hbc' f g h hf hg
  refine ezHom_natural K _ _ _ _ _ _ _ fun n γ δ => Subtype.ext (ContinuousMap.ext fun ⟨p, t⟩ => ?_)
  have hs {x : ℝ} (hx : x ∈ Icc a c) (hx' : (h.1 ⟨x, hx⟩ : ℝ) = t) : h.1.symm t = ⟨x, hx⟩ :=
    (congrArg h.1.symm (Subtype.ext hx')).symm.trans (h.1.symm_apply_apply _)
  obtain ht | ht := le_total (t : ℝ) b'
  · let x := f.1.symm ⟨t, t.2.1, ht⟩
    have hx : h.1.symm t = ⟨x, x.2.1, x.2.2.trans hbc.le⟩ := hs _ <|
      (hf x _ rfl).symm.trans (congrArg Subtype.val (f.1.apply_symm_apply ⟨t, t.2.1, ht⟩))
    refine Eq.trans ?_ (concat_of_le hab' hbc' _ _ ht).symm
    refine (congrArg (fun t => (concat P y Q hab hbc n γ δ).1 (p, t)) hx).trans ?_
    exact concat_of_le hab hbc γ δ x.2.2
  · let x := g.1.symm ⟨t, ht, t.2.2⟩
    have hx : h.1.symm t = ⟨x, hab.le.trans x.2.1, x.2.2⟩ := hs _ <|
      (hg x _ rfl).symm.trans (congrArg Subtype.val (g.1.apply_symm_apply ⟨t, ht, t.2.2⟩))
    refine Eq.trans ?_ (concat_of_ge hab' hbc' _ _ ht).symm
    refine (congrArg (fun t => (concat P y Q hab hbc n γ δ).1 (p, t)) hx).trans ?_
    exact concat_of_ge hab hbc γ δ (t := ⟨x, hab.le.trans x.2.1, x.2.2⟩) x.2.1

/-- The constant map. -/
def constant (x : T) (J : OneBall) : (paths {x} {x} J) _⦋0⦌ := ⟨.const _ x, fun _ => ⟨rfl, rfl⟩⟩

/-- The product morphisms are the constant maps. -/
def product (x : T) (J : OneBall) : 𝟙_ _ ⟶ (chains K {x} {x}).obj J :=
  unitHom (simplexChain K (constant x J))

theorem product_map (x : T) {J J' : OneBall} (f : J ⟶ J') :
    product K x J ≫ (chains K {x} {x}).map f = product K x J' :=
  (unitHom_comp _ _).trans (congrArg unitHom (chainComplexMap_simplexChain K _ _))

section Extend

variable {a b c : ℝ}

/-- The map of an interval to its lower part. -/
def toLower (hab : a < b) (hbc : b ≤ c) : EndMap (.mk (hab.trans_le hbc)) (.mk hab) :=
  ⟨⟨fun t => projIcc a b hab.le t, by fun_prop⟩, projIcc_left hab.le,
    projIcc_of_right_le hab.le hbc⟩

/-- The map of an interval to its upper part. -/
def toUpper (hab : a ≤ b) (hbc : b < c) : EndMap (.mk (hab.trans_lt hbc)) (.mk hbc) :=
  ⟨⟨fun t => projIcc b c hbc.le t, by fun_prop⟩, projIcc_of_le_left hbc.le hab,
    projIcc_right hbc.le⟩

/-- Gluing on a constant map above. -/
theorem padAbove_eq (P : Set T) (y : T) (hab : a < b) (hbc : b ≤ c) :
    GluingMap.padAbove (comp K P y {y}) (product K y) hab hbc =
      chainsMap K P {y} (toLower hab hbc) := by
  rw [GluingMap.padAbove]
  split_ifs with h
  · refine (congrArg _ (ezHom_vertex_right K _ _ (constant y (.mk h)) _ fun n θ γ => ?_)).trans
      (Iso.inv_hom_id_assoc _ _)
    refine Subtype.ext (ContinuousMap.ext fun ⟨p, t⟩ => ?_)
    obtain ht | ht := le_total (t : ℝ) b
    · exact (concat_of_le hab h _ _ ht).trans
        (congrArg (fun t => γ.1 (p, t)) (projIcc_of_mem hab.le ⟨t.2.1, ht⟩)).symm
    · exact (concat_of_ge hab h γ _ ht).trans ((γ.2 p).2.symm.trans
        (congrArg (fun t => γ.1 (p, t)) (projIcc_of_right_le hab.le ht)).symm)
  · obtain rfl := hbc.antisymm (not_lt.1 h)
    refine congrArg (fun φ => SSet.chainComplexMap φ (ModuleCat.of K K)) ?_
    ext n γ
    exact Subtype.ext (ContinuousMap.ext fun z =>
      congrArg (fun t => γ.1 (z.1, t)) (projIcc_val hab.le z.2).symm)

/-- Gluing on a constant map below. -/
theorem padBelow_eq (x : T) (Q : Set T) (hab : a ≤ b) (hbc : b < c) :
    GluingMap.padBelow (comp K {x} x Q) (product K x) hab hbc =
      chainsMap K {x} Q (toUpper hab hbc) := by
  rw [GluingMap.padBelow]
  split_ifs with h
  · refine (congrArg _ (ezHom_vertex_left K _ _ (constant x (.mk h)) _ fun n θ γ => ?_)).trans
      (Iso.inv_hom_id_assoc _ _)
    refine Subtype.ext (ContinuousMap.ext fun ⟨p, t⟩ => ?_)
    obtain ht | ht := le_total (t : ℝ) b
    · exact (concat_of_le h hbc _ γ ht).trans ((γ.2 p).1.symm.trans
        (congrArg (fun t => γ.1 (p, t)) (projIcc_of_le_left hbc.le ht)).symm)
    · exact (concat_of_ge h hbc _ _ ht).trans
        (congrArg (fun t => γ.1 (p, t)) (projIcc_of_mem hbc.le ⟨ht, t.2.2⟩)).symm
  · obtain rfl := hab.antisymm (not_lt.1 h)
    refine congrArg (fun φ => SSet.chainComplexMap φ (ModuleCat.of K K)) ?_
    ext n γ
    exact Subtype.ext (ContinuousMap.ext fun z =>
      congrArg (fun t => γ.1 (z.1, t)) (projIcc_val hbc.le z.2).symm)

end Extend

/-- The gluing of constant maps is constant. -/
theorem product_comp (x : T) {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    (λ_ _).inv ≫ (product K x _ ⊗ₘ product K x _) ≫ comp K {x} x {x} hab hbc = product K x _ := by
  have h := padAbove_eq K {x} x hab hbc.le
  rw [GluingMap.padAbove, dif_pos hbc] at h
  rw [MonoidalCategory.tensorHom_def, Category.assoc, unitors_inv_equal,
    ← rightUnitor_inv_naturality_assoc, h]
  exact (unitHom_comp _ _).trans (congrArg unitHom (chainComplexMap_simplexChain K _ _))

section Homotopy

variable {J J' : OneBall}

/-- The points on the way from `f t` to `t`. -/
def slide (f : C(J.carrier, J.carrier)) {U : Type} [TopologicalSpace U] (s : C(U, Icc (0 : ℝ) 1)) :
    C(U × J.carrier, U × J.carrier) where
  toFun z := (z.1, ⟨AffineMap.lineMap (f z.2 : ℝ) (z.2 : ℝ) (s z.1 : ℝ),
    (convex_Icc _ _).lineMap_mem (f z.2).2 z.2.2 (s z.1).2⟩)

theorem slide_of_eq {f : C(J.carrier, J.carrier)} {U : Type} [TopologicalSpace U]
    (s : C(U, Icc (0 : ℝ) 1)) (u : U) {t : J.carrier} (ht : f t = t) :
    slide f s (u, t) = (u, t) :=
  Prod.ext rfl (Subtype.ext ((congrArg (fun r : J.carrier => AffineMap.lineMap (r : ℝ) (t : ℝ)
    (s u : ℝ)) ht).trans (AffineMap.lineMap_same_apply _ _)))

/-- Maps of an interval in itself that preserve the ends act on the maps to `T` by maps homotopic to
the identity. -/
def reparamHomotopy (P Q : Set T) (f : EndMap J J) : SSet.Homotopy (reparam P Q f) (𝟙 _) where
  h :=
    { app n := ↾fun x =>
        ⟨x.1.1.comp (slide f.1 ⟨height x.2, (isPL_height x.2).continuous⟩), fun p =>
          ⟨(congrArg (fun z => x.1.1 z ∈ P) (slide_of_eq _ p f.2.1)).mpr (x.1.2 p).1,
            (congrArg (fun z => x.1.1 z ∈ Q) (slide_of_eq _ p f.2.2)).mpr (x.1.2 p).2⟩⟩
      naturality m n θ := by
        ext x
        refine Subtype.ext (ContinuousMap.ext fun z => ?_)
        refine congrArg x.1.1 (Prod.ext rfl (Subtype.ext ?_))
        exact congrArg (fun s : Icc (0 : ℝ) 1 => AffineMap.lineMap (f.1 z.2 : ℝ) (z.2 : ℝ) (s : ℝ))
          (height_map θ x.2 z.1) }
  h₀ := by
    ext n x
    refine Subtype.ext (ContinuousMap.ext fun z => congrArg x.1 (Prod.ext rfl (Subtype.ext ?_)))
    refine (congrArg (AffineMap.lineMap (f.1 z.2 : ℝ) (z.2 : ℝ)) (height_const 0 z.1)).trans ?_
    rw [Pi.single_eq_of_ne one_ne_zero]
    exact AffineMap.lineMap_apply_zero _ _
  h₁ := by
    ext n x
    refine Subtype.ext (ContinuousMap.ext fun z => congrArg x.1 (Prod.ext rfl (Subtype.ext ?_)))
    refine (congrArg (AffineMap.lineMap (f.1 z.2 : ℝ) (z.2 : ℝ)) (height_const 1 z.1)).trans ?_
    rw [Pi.single_eq_same]
    exact AffineMap.lineMap_apply_one _ _
  rel := by
    ext n x
    exact x.1.2.elim

/-- Moving a map to another interval and back by maps that preserve the ends is homotopic to the
identity. -/
theorem nonempty_homotopy (P Q : Set T) (f : J ⟶ J') (s : EndMap J J') :
    Nonempty (Homotopy ((chains K P Q).map f ≫ chainsMap K P Q s) (𝟙 _)) :=
  ⟨(Homotopy.ofEq (chainsMap_comp K P Q (inverse f) s)).trans
    (((reparamHomotopy P Q ((inverse f).comp s)).chainComplexMap (ModuleCat.of K K)).trans
      (Homotopy.ofEq (((SSet.chainComplexFunctor _).obj (ModuleCat.of K K)).map_id _)))⟩

end Homotopy

variable (T) in
/-- The chains on the maps from intervals to `T` form an A∞ category whose objects are the points
of `T`. -/
theorem exists_category : ∃ A : AInfinityCategory fun x y : T => chains K {x} {y},
    A.comp = (fun x y z => comp K {x} y {z}) ∧ A.product = product K := by
  refine AInfinityCategory.exists_of_homotopy _ (fun x y z => comp_natural K {x} y {z})
    (fun x y z t _ _ _ _ => comp_assoc K {x} y z {t}) _ (fun x _ _ => product_map K x)
    (fun x _ _ _ => product_comp K x) fun x y a b ha hab hb f => ?_
  rw [padAbove_eq, padBelow_eq, chainsMap_comp]
  exact nonempty_homotopy K {x} {y} f ((toLower hab hb).comp (toUpper ha (hab.trans_le hb)))

variable {K} {A : AInfinityCategory fun x y : T => chains K {x} {y}}
  (hA : A.comp = fun x y z => comp K {x} y {z}) (hA' : A.product = product K)

include hA hA'

/-- The maps whose first end lies in `P` form a right module. -/
theorem exists_rightModule (P : Set T) : ∃ M : A.RightModule fun x => chains K P {x},
    M.act = fun x y => comp K P x {y} := by
  refine A.exists_rightModule_of_homotopy _ (fun x y => comp_natural K P x {y})
    (fun x y z _ _ _ _ => hA ▸ comp_assoc K P x y {z}) fun x b hb hb' f => ?_
  rw [hA', padAbove_eq]
  exact nonempty_homotopy K P {x} f (toLower hb hb')

/-- The maps whose last end lies in `Q` form a left module. -/
theorem exists_leftModule (Q : Set T) : ∃ N : A.LeftModule fun x => chains K {x} Q,
    N.act = fun x y => comp K {x} y Q := by
  refine A.exists_leftModule_of_homotopy _ (fun x y => comp_natural K {x} y Q)
    (fun x y z _ _ _ _ => hA ▸ comp_assoc K {x} y z Q) fun x a ha ha' f => ?_
  rw [hA', padBelow_eq]
  exact nonempty_homotopy K {x} Q f (toUpper ha ha')

end PLBlob.PathCategory

end
