import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.SSet.NerveOp
import Canon.Lemmas.SSet.NerveZeroVertex
import Canon.Models.TruthValueColimit

/-!
# The point presheaf on the natural numbers as a colimit of representables

On the nerve of the natural numbers the presheaves that are the point at the numbers up to `n`
and empty beyond have initial elements, and form a chain of which the presheaf with value the
point everywhere is the colimit.

## Main results

* `SSet.PresheafChain.exists_colimit_chain`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Limits SimplicialCategory InfinityCat TruthValues PointComma

noncomputable section

namespace SSet.PresheafChain

/-- The natural numbers, in the universe of presheaves. -/
abbrev Chain : Type (u + 1) := ULift.{u + 1} ℕ

/-- The shape and the ∞-category presheaves are taken on. -/
abbrev N : SSet.{u + 1} := nerve Chain.{u}

/-- An arrow of the chain goes up. -/
theorem down_le {a b : Chain.{u}} (f : a ⟶ b) : a.down ≤ b.down := by
  have h : a ≤ b := leOfHom f
  exact h

/-- The numbers from `c` on. -/
structure Tail (c : ℕ) : Type (u + 1) where
  val : Chain.{u}
  le : c ≤ val.down

instance (c : ℕ) : Category.{0} (Tail.{u} c) where
  Hom a b := PLift (a.val.down ≤ b.val.down)
  id a := ⟨le_rfl⟩
  comp f g := ⟨f.down.trans g.down⟩

instance (c : ℕ) : Quiver.IsThin (Tail.{u} c) := fun _ _ => ⟨fun ⟨_⟩ ⟨_⟩ => rfl⟩

/-- The number `c` is initial from `c` on. -/
def tailInitial (c : ℕ) : IsInitial (⟨⟨c⟩, le_rfl⟩ : Tail.{u} c) :=
  IsInitial.ofUniqueHom (fun a => ⟨a.le⟩) fun _ _ => Subsingleton.elim _ _

/-- The inclusion of the numbers from `c` on. -/
def tailMap (c : ℕ) : nerve (Tail.{u} c) ⟶ N.{u} where
  app n := ↾fun σ => Monotone.functor (f := fun j : Fin (n.unop.len + 1) => (σ.obj j).val)
    fun _ _ hj => (σ.map (homOfLE hj)).down
  naturality n m φ := by
    refine ConcreteCategory.hom_ext _ _ fun σ => ?_
    exact nerve.ext_of_isThin (C := Chain.{u}) (funext fun _ => rfl)

instance mono_tailMap (c : ℕ) : Mono (tailMap.{u} c) :=
  (NatTrans.mono_iff_mono_app _).2 fun n => (mono_iff_injective _).2 fun σ τ h =>
    nerve.ext_of_isThin (funext fun j => by
      have e := congrArg (fun ρ : ComposableArrows Chain.{u} n.unop.len => ρ.obj j) h
      change (σ.obj j).val = (τ.obj j).val at e
      rcases hσ : σ.obj j with ⟨a, ha⟩
      rcases hτ : τ.obj j with ⟨b, hb⟩
      rw [hσ, hτ] at e
      subst e
      rfl)

/-- The number under a vertex. -/
abbrev num (x : N.{u} _⦋0⦌) : ℕ := (nerveEquiv x).down

/-- A vertex lies in the tail exactly when its number is at least `c`. -/
theorem mem_range_tailMap (c : ℕ) (x : N.{u} _⦋0⦌) :
    x ∈ (Subcomplex.range (tailMap.{u} c)).obj (op ⦋0⦌) ↔ c ≤ num x := by
  constructor
  · rintro ⟨σ, rfl⟩
    exact (σ.obj 0).le
  · intro hx
    exact ⟨nerveEquiv.symm ⟨nerveEquiv x, hx⟩, nerve.ext_of_isThin (funext fun j => by
      fin_cases j; rfl)⟩

/-- The tail is upwards closed. -/
theorem tailMap_upwardClosed (c n : ℕ) (s : N.{u} _⦋n⦌)
    (hs : N.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op s ∈
      (Subcomplex.range (tailMap.{u} c)).obj (op ⦋0⦌)) :
    s ∈ (Subcomplex.range (tailMap.{u} c)).obj (op ⦋n⦌) := by
  have h0 := (mem_range_tailMap c _).1 hs
  have hj : ∀ j : Fin (n + 1), c ≤ (s.obj j).down := fun j =>
    le_trans h0 (down_le
      (s.map (homOfLE (Fin.zero_le j))))
  refine ⟨({ obj := fun j => ⟨s.obj j, hj j⟩
             map := fun f => ⟨down_le
               (s.map f)⟩ } : ComposableArrows (Tail.{u} c) n),
    nerve.ext_of_isThin rfl⟩

/-- The number under a vertex of the opposite. -/
abbrev opNum (a : N.{u}.op _⦋0⦌) : ℕ := num (opObjEquiv a)

/-- Along an edge of the opposite the numbers decrease. -/
theorem opNum_edge (e : N.{u}.op _⦋1⦌) : opNum (N.{u}.op.δ 0 e) ≤ opNum (N.{u}.op.δ 1 e) := by
  exact down_le
    ((opObjEquiv e).map' 0 1)

/-- Where the chain and its cocone take the value the point. -/
def above (z : (N.{u}.op ⊗ (N.{u} ⊗ Δ[1])) _⦋0⦌) : Prop :=
  stdSimplex.obj₀Equiv z.2.2 = 1 ∨ opNum z.1 ≤ num z.2.1

theorem above_mono (e : (N.{u}.op ⊗ (N.{u} ⊗ Δ[1])) _⦋1⦌)
    (he : above ((N.{u}.op ⊗ (N.{u} ⊗ Δ[1])).δ 1 e)) :
    above ((N.{u}.op ⊗ (N.{u} ⊗ Δ[1])).δ 0 e) := by
  rcases he with he | he
  · left
    have h := InfinityCat.stdSimplex_δ_one_le_δ_zero e.2.2
    have key : ∀ a b : Fin 2, a ≤ b → a = 1 → b = 1 := by decide
    exact key _ _ h he
  · right
    exact (opNum_edge e.1).trans (he.trans
      (down_le (e.2.1.map' 0 1)))

/-- The cylinder of the chain, with truth values as values. -/
def truthMap : N.{u}.op ⊗ (N.{u} ⊗ Δ[1]) ⟶ Spc.{u} :=
  ι₁ ≫ (exists_tail (SSet.const emptyV.{u}) above above_mono fun a _ => by
    rw [SSet.const_app_vertex]
    exact inferInstanceAs (IsEmpty PEmpty)).choose

theorem truthMap_obj (z : (N.{u}.op ⊗ (N.{u} ⊗ Δ[1])) _⦋0⦌) :
    (truthMap.{u}.app _ z).obj ⟨⟨0⟩⟩ = truthKan.{u} (above z) :=
  (exists_tail (SSet.const emptyV.{u}) above above_mono fun a _ => by
    rw [SSet.const_app_vertex]
    exact inferInstanceAs (IsEmpty PEmpty)).choose_spec.2 z

theorem truthMap_of_above {z : (N.{u}.op ⊗ (N.{u} ⊗ Δ[1])) _⦋0⦌} (hz : above z) :
    truthMap.{u}.app _ z = kanComplexNerve.point.{u} :=
  vertex_ext _ _ ((truthMap_obj z).trans (truthKan_of hz))

theorem truthMap_of_not_above {z : (N.{u}.op ⊗ (N.{u} ⊗ Δ[1])) _⦋0⦌} (hz : ¬ above z) :
    truthMap.{u}.app _ z = emptyV.{u} :=
  vertex_ext _ _ ((truthMap_obj z).trans (truthKan_of_not hz))

/-- The cocone. -/
def cylinder : N.{u} ⊗ Δ[1] ⟶ presheaves.{u} N.{u} := curry truthMap

/-- The chain. -/
def chain : N.{u} ⟶ presheaves.{u} N.{u} := ι₀ ≫ cylinder

/-- The value of a member of the chain at a vertex. -/
theorem homOfVertex_chain_app (k : N.{u} _⦋0⦌) (a : N.{u}.op _⦋0⦌) :
    (homOfVertex (chain.app _ k)).app _ a =
      truthMap.{u}.app _ (a, (ι₀ : N.{u} ⟶ N.{u} ⊗ Δ[1]).app _ k) :=
  (homOfVertex_app_eq_evalPair _ _).trans (evalPair_curry _ _ _)

/-- Above is membership up to the number, at the bottom of the cylinder. -/
theorem above_bottom_iff (k : N.{u} _⦋0⦌) (a : N.{u}.op _⦋0⦌) :
    above (a, (ι₀ : N.{u} ⟶ N.{u} ⊗ Δ[1]).app _ k) ↔ opNum a ≤ num k := by
  refine ⟨fun h => h.resolve_left ?_, Or.inr⟩
  exact (by decide : (0 : Fin 2) ≠ 1)

/-- The point presheaf is the apex. -/
theorem ι₁_cylinder : ι₁ ≫ cylinder.{u} =
    SSet.const (diagramVertex (SSet.const kanComplexNerve.point.{u}) :
      (presheaves.{u} N.{u}) _⦋0⦌) := by
  apply uncurry_injective
  rw [uncurry_natural_left, cylinder]
  refine (congrArg (_ ≫ ·) (uncurry_curry truthMap.{u})).trans ?_
  refine hom_eq_of_forall_eq_point (fun z => truthMap_of_above (Or.inl ?_)) fun z => ?_
  · rfl
  · refine (uncurry_app_pair _ z.1 z.2).trans ?_
    rw [SSet.const_app_vertex]
    refine (homOfVertex_app_eq_evalPair _ _).symm.trans ?_
    rw [homOfVertex_diagramVertex_eq]
    exact SSet.const_app_vertex _ _

theorem quasicategory_spaces : kanComplexNerve.{u}.Quasicategory :=
  CoherentNerve.quasicategory_simplicialNerve

/-- The cocone is a colimit cocone. -/
theorem isColimitCocone_cylinder :
    InfinityCat.IsColimitCocone cylinder.{u}
      (diagramVertex (SSet.const kanComplexNerve.point.{u})) := by
  have := quasicategory_spaces.{u}
  refine InfinityCat.isColimitCocone_of_evalAt ι₁_cylinder fun a => ?_
  have hx : (SSet.evalAt kanComplexNerve.{u} a).app _
      (diagramVertex (SSet.const kanComplexNerve.point.{u})) = kanComplexNerve.point.{u} :=
    (evalAt_app_eq_homOfVertex_app _ _).trans
      ((congrArg (fun f : N.{u}.op ⟶ Spc.{u} => f.app _ a)
        (homOfVertex_diagramVertex_eq _)).trans (SSet.const_app_vertex _ _))
  rw [hx]
  have hv : ∀ z : (N.{u} ⊗ Δ[1]) _⦋0⦌,
      (cylinder ≫ SSet.evalAt kanComplexNerve.{u} a).app _ z = truthMap.app _ (a, z) := fun z => by
    refine (congrArg (fun φ : N.{u} ⊗ Δ[1] ⟶ kanComplexNerve.{u} => φ.app _ z)
      (InfinityCat.comp_evalAt cylinder.{u} a)).trans ?_
    refine (congrArg (fun φ : N.{u}.op ⊗ (N.{u} ⊗ Δ[1]) ⟶ kanComplexNerve.{u} =>
      (lift (SSet.const a) (𝟙 (N.{u} ⊗ Δ[1])) ≫ φ).app _ z) (uncurry_curry truthMap.{u})).trans ?_
    exact congrArg (fun t => truthMap.{u}.app _ (t, z))
      (InfinityCat.const_app_vertex (X := N.{u} ⊗ Δ[1]) a z)
  refine isColimitCocone_of_upwardClosed (tailInitial (opNum a)) (tailMap (opNum a))
    (tailMap_upwardClosed _) _ ?_ (fun z => ?_) fun k hk => ?_
  · rw [← Category.assoc, ι₁_cylinder, SSet.const_comp, hx]
  · exact (hv _).trans (truthMap_of_above ((above_bottom_iff _ a).2 (z.obj 0).le))
  · exact (hv _).trans (truthMap_of_not_above fun h =>
      hk ((mem_range_tailMap _ _).2 ((above_bottom_iff k a).1 h)))

/-- The numbers up to `n`, in the dual order. -/
abbrev Below (n : ℕ) : Type (u + 1) := {a : Chain.{u}ᵒᵈ // (OrderDual.ofDual a).down ≤ n}

/-- The nerve of the numbers up to `n`, in the opposite. -/
def belowMap (n : ℕ) : nerve (Below.{u} n) ⟶ N.{u}.op :=
  nerveMap (show Monotone (Subtype.val : Below.{u} n → Chain.{u}ᵒᵈ) from fun _ _ h => h).functor ≫
    (nerveOpIso Chain.{u}).inv

theorem belowMap_opNum (n : ℕ) (v : (nerve (Below.{u} n)) _⦋0⦌) :
    opNum ((belowMap n).app _ v) = (OrderDual.ofDual (nerveEquiv v).1).down := by
  have h := nerveEquiv_nerveOpIso_hom_app ((belowMap.{u} n).app _ v)
  have e : belowMap.{u} n ≫ (nerveOpIso Chain.{u}).hom =
      nerveMap (show Monotone (Subtype.val : Below.{u} n → Chain.{u}ᵒᵈ) from
        fun _ _ h => h).functor := by
    rw [belowMap, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [show (nerveOpIso Chain.{u}).hom.app _ ((belowMap.{u} n).app _ v) = _ from
    congrArg (fun φ : nerve (Below.{u} n) ⟶ nerve Chain.{u}ᵒᵈ => φ.app _ v) e] at h
  exact (congrArg (fun t => (OrderDual.ofDual t).down) h).symm

instance mono_belowMap (n : ℕ) : Mono (belowMap.{u} n) := by
  have : Mono (nerveMap (show Monotone (Subtype.val : Below.{u} n → Chain.{u}ᵒᵈ) from
      fun _ _ h => h).functor) :=
    (NatTrans.mono_iff_mono_app _).2 fun d => (mono_iff_injective _).2 fun σ τ h =>
      nerve.ext_of_isThin (funext fun i => Subtype.ext (congrArg
        (fun ρ : ComposableArrows Chain.{u}ᵒᵈ d.unop.len => ρ.obj i) h))
  exact mono_comp _ _

/-- A simplex of the opposite all of whose numbers are at most `n` lies in the image. -/
theorem mem_range_belowMap (n : ℕ) {d : SimplexCategoryᵒᵖ} (s : N.{u}.op.obj d)
    (hs : ∀ f : ⦋0⦌ ⟶ d.unop, opNum (N.{u}.op.map f.op s) ≤ n) :
    s ∈ (Subcomplex.range (belowMap.{u} n)).obj d := by
  obtain ⟨⟨m⟩⟩ := d
  set τ := (nerveOpIso Chain.{u}).hom.app _ s with hτ
  have hb : ∀ i : Fin (m + 1), (OrderDual.ofDual (τ.obj i)).down ≤ n := fun i => by
    have e := nerveEquiv_nerveOpIso_hom_app (N.{u}.op.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op s)
    rw [NatTrans.naturality_apply (nerveOpIso Chain.{u}).hom
      (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op s] at e
    refine le_of_eq_of_le ?_ (hs (SimplexCategory.const ⦋0⦌ ⦋m⦌ i))
    exact congrArg (fun t => (OrderDual.ofDual t).down) e
  refine ⟨({ obj := fun i => ⟨τ.obj i, hb i⟩
             map := fun f => homOfLE (show τ.obj _ ≤ τ.obj _ from leOfHom (τ.map f)) } :
      ComposableArrows (Below.{u} n) m), ?_⟩
  have : IsIso ((nerveOpIso Chain.{u}).hom.app (op ⦋m⦌)) := inferInstance
  apply ((isIso_iff_bijective ((nerveOpIso Chain.{u}).hom.app (op ⦋m⦌))).1 this).1
  refine Eq.trans ?_ hτ
  have e : belowMap.{u} n ≫ (nerveOpIso Chain.{u}).hom =
      nerveMap (show Monotone (Subtype.val : Below.{u} n → Chain.{u}ᵒᵈ) from
        fun _ _ h => h).functor := by
    rw [belowMap, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine (congrArg (fun φ : nerve (Below.{u} n) ⟶ nerve Chain.{u}ᵒᵈ => φ.app _ _) e).trans ?_
  exact nerve.ext_of_isThin rfl

/-- A pullback whose projection factors through a monomorphism restricts along it. -/
theorem nonempty_pullback_iso_of_factor {A C X Y : SSet.{u}} {f : A ⟶ C} {g : X ⟶ C} {g' : Y ⟶ C}
    (j : Y ⟶ X) [Mono j] (hg : j ≫ g = g') (r : pullback f g ⟶ Y)
    (hr : r ≫ j = pullback.snd f g) : Nonempty (pullback f g' ≅ pullback f g) := by
  have h₁ : pullback.fst f g' ≫ f = (pullback.snd f g' ≫ j) ≫ g := by
    rw [Category.assoc, hg, pullback.condition]
  have h₂ : pullback.fst f g ≫ f = r ≫ g' := by
    rw [← hg, reassoc_of% hr, pullback.condition]
  refine ⟨⟨pullback.lift _ _ h₁, pullback.lift _ _ h₂, ?_, ?_⟩⟩
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, ← cancel_mono j, Category.assoc, hr, pullback.lift_snd,
        Category.id_comp]
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd, hr,
        Category.id_comp]

/-- A comma object whose second vertices lie in the image of a monomorphism restricts along it. -/
theorem nonempty_comma_comp_iso {E F F' B : SSet.{u}} (p : E ⟶ B) (q : F ⟶ B) (j : F' ⟶ F)
    [Mono j] (hj : Subcomplex.range (comma.toProd p q ≫ snd E F) ≤ Subcomplex.range j) :
    Nonempty (comma p (j ≫ q) ≅ comma p q) := by
  have : Mono (𝟙 E ⊗ₘ j) := (NatTrans.mono_iff_mono_app _).2 fun d =>
    (mono_iff_injective _).2 fun x y h => Prod.ext (congrArg Prod.fst h :)
      ((mono_iff_injective (j.app d)).1 inferInstance (congrArg Prod.snd h :))
  have hJ : inv (Subcomplex.toRange j) ≫ j = (Subcomplex.range j).ι := by
    rw [IsIso.inv_comp_eq, Subcomplex.toRange_ι]
  have hr : (Subcomplex.lift (comma.toProd p q ≫ snd E F) hj ≫ inv (Subcomplex.toRange j)) ≫ j =
      comma.toProd p q ≫ snd E F := by
    rw [Category.assoc, hJ, Subcomplex.lift_ι]
  refine nonempty_pullback_iso_of_factor (𝟙 E ⊗ₘ j) ?_
    (lift (comma.toProd p q ≫ fst E F)
      (Subcomplex.lift (comma.toProd p q ≫ snd E F) hj ≫ inv (Subcomplex.toRange j))) ?_
  · exact (tensorHom_comp_tensorHom _ _ _ _).trans (congrArg₂ (fun a b => a ⊗ₘ b)
      (Category.id_comp _) (Category.assoc _ _ _).symm)
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (tensorHom_fst _ _)).trans
        ((lift_fst_assoc _ _ _).trans (Category.comp_id _)))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (tensorHom_snd _ _)).trans
        ((lift_snd_assoc _ _ _).trans hr))

/-- The elements of a member of the chain have an initial object. -/
theorem exists_isHomInitial_elements (k : N.{u} _⦋0⦌) :
    ∃ v, IsHomInitial (comma (SSet.const (X := (Δ[0] : SSet.{u + 1})) kanComplexNerve.point.{u})
      (homOfVertex (chain.app _ k))) v := by
  let q := homOfVertex (chain.app _ k)
  let j := belowMap.{u} (num k)
  have hq : ∀ b, (j ≫ q).app _ b = kanComplexNerve.point.{u} := fun b =>
    (homOfVertex_chain_app k _).trans (truthMap_of_above ((above_bottom_iff _ _).2
      ((belowMap_opNum _ b).trans_le (nerveEquiv b).2)))
  obtain ⟨e⟩ := nonempty_comma_point_iso (j ≫ q) hq
  obtain ⟨e'⟩ := nonempty_comma_comp_iso
    (SSet.const (X := (Δ[0] : SSet.{u + 1})) kanComplexNerve.point.{u}) q j (by
    rintro d _ ⟨w, rfl⟩
    refine mem_range_belowMap _ _ fun f => ?_
    let v := (comma (SSet.const (X := (Δ[0] : SSet.{u + 1})) kanComplexNerve.point.{u}) q).map f.op w
    refine le_of_eq_of_le (congrArg opNum (NatTrans.naturality_apply
      (comma.toProd (SSet.const (X := (Δ[0] : SSet.{u + 1})) kanComplexNerve.point.{u}) q ≫
        snd _ _) f.op w).symm) ?_
    change opNum ((comma.toProd _ q).app _ v).2 ≤ _
    obtain ⟨h0, h1⟩ := evalPair_toArrow
      (SSet.const (X := (Δ[0] : SSet.{u + 1})) kanComplexNerve.point.{u}) q v
    by_contra hn
    obtain ⟨g⟩ := nonempty_hom_of_arrow
      (homOfVertex ((comma.toArrow _ q).app _ v) : Δ[1] ⟶ kanComplexNerve.{u})
    rw [(homOfVertex_app_eq_evalPair _ _).trans (h0.trans (SSet.const_app_vertex _ _)),
      (homOfVertex_app_eq_evalPair _ _).trans (h1.trans ((homOfVertex_chain_app k _).trans
        (truthMap_of_not_above fun h => hn ((above_bottom_iff k _).1 h))))] at g
    exact (g.app _ (stdSimplex.obj₀Equiv.symm 0) : PEmpty).elim)
  have hi : IsHomInitial (nerve (Below.{u} (num k)))
      (nerveEquiv.symm ⟨OrderDual.toDual ⟨num k⟩, le_rfl⟩) :=
    (isHomInitial_nerve_iff_isInitial _).2
      ⟨IsInitial.ofUniqueHom (fun a => homOfLE
        (show OrderDual.toDual (⟨num k⟩ : Chain.{u}) ≤ a.1 from a.2)) fun _ _ =>
          Subsingleton.elim _ _⟩
  exact ⟨_, (isHomInitial_iff_of_iso (e.symm ≪≫ e') _).2 hi⟩

/-- The point presheaf on the natural numbers is the colimit of a chain of presheaves with initial
elements. -/
theorem exists_colimit_chain :
    ∃ c : (coconeSpace chain.{u}) _⦋0⦌, SSet.IsColimitCocone c ∧
      coconeApex c = diagramVertex (SSet.const kanComplexNerve.point.{u}) := by
  obtain ⟨c, hl, ha⟩ := exists_coconeCylinder_eq (p := chain.{u}) cylinder
    (diagramVertex (SSet.const kanComplexNerve.point.{u})) rfl ι₁_cylinder
  refine ⟨c, InfinityCat.IsColimitCocone.sset ?_, ha⟩
  rw [hl, ha]
  exact isColimitCocone_cylinder

end SSet.PresheafChain

end
