import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AdjointPair
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Loops.Membership

/-!
# Iterated loops as loops of endomorphisms

The loops in `k + 1` directions at an object are the loops in `k` directions, at the identity, of
the space of endomorphisms of the object in the first direction.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon.MultiSimplicialSpace

variable {k : ℕ}

/-- An index of `(k + 1)`-fold loops is an interval in front of one of `k`-fold loops. -/
theorem innerIncl_succ_obj (j : MultiSimplex 1) (l : Fin (k + 1 + 1)) :
    (MultiSimplex.innerIncl fun _ : Fin (k + 1) ↦ ⦋1⦌).obj j l =
      (MultiSimplex.cons (k + 1)).obj
        (⦋1⦌, (MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j) l := by
  induction l using Fin.cases with
  | zero => rfl
  | succ l =>
    induction l using Fin.addCases with
    | left i =>
      change (MultiSimplex.innerIncl fun _ : Fin (k + 1) ↦ ⦋1⦌).obj j (Fin.castAdd 1 i.succ) =
        (MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j (Fin.castAdd 1 i)
      simp [MultiSimplex.innerIncl, Functor.pi']
    | right i =>
      obtain rfl : i = 0 := Subsingleton.elim _ _
      change (MultiSimplex.innerIncl fun _ : Fin (k + 1) ↦ ⦋1⦌).obj j (Fin.natAdd (k + 1) 0) =
        (MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j (Fin.natAdd k 0)
      simp [MultiSimplex.innerIncl, Functor.pi']

/-- Equal functors agree on maps up to the identifications of their values. -/
theorem map_comp_eqToHom_of_eq {C D : Type*} [Category C] [Category D] {F G : C ⥤ D} (h : F = G)
    {x y : C} (g : x ⟶ y) (hx : F.obj x = G.obj x) (hy : F.obj y = G.obj y) :
    F.map g ≫ eqToHom hy = eqToHom hx ≫ G.map g := by
  subst h
  simp

/-- Indices of `(k + 1)`-fold loops are intervals in front of those of `k`-fold loops, as
functors of the remaining index. -/
def innerInclSuccIso (k : ℕ) :
    (MultiSimplex.innerIncl fun _ : Fin (k + 1) ↦ ⦋1⦌ : MultiSimplex 1 ⥤ MultiSimplex (k + 1 + 1)) ≅
      (MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌) ⋙
        (Functor.curry.obj (MultiSimplex.cons (k + 1))).obj ⦋1⦌ :=
  NatIso.ofComponents (fun j ↦ Pi.isoMk fun l ↦ eqToIso (innerIncl_succ_obj j l))
    fun {j j'} g ↦ funext fun l ↦ by
      change (MultiSimplex.innerIncl fun _ : Fin (k + 1) ↦ ⦋1⦌).map g l ≫
          eqToHom (innerIncl_succ_obj j' l) = eqToHom (innerIncl_succ_obj j l) ≫
        ((Functor.curry.obj (MultiSimplex.cons (k + 1))).obj ⦋1⦌).map
          ((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).map g) l
      induction l using Fin.cases with
      | zero => exact (Category.comp_id _).trans (Category.id_comp _).symm
      | succ l =>
        induction l using Fin.addCases with
        | left i =>
          change (MultiSimplex.innerIncl fun _ : Fin (k + 1) ↦ ⦋1⦌).map g (Fin.castAdd 1 i.succ) ≫
              _ = _ ≫ (MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).map g (Fin.castAdd 1 i)
          refine map_comp_eqToHom_of_eq ?_ g _ _
          change Fin.addCases (motive := fun _ ↦ MultiSimplex 1 ⥤ SimplexCategory) _ _
              (Fin.castAdd 1 i.succ) =
            Fin.addCases (motive := fun _ ↦ MultiSimplex 1 ⥤ SimplexCategory) _ _ (Fin.castAdd 1 i)
          rw [Fin.addCases_left, Fin.addCases_left]
        | right i =>
          obtain rfl : i = 0 := Subsingleton.elim _ _
          change (MultiSimplex.innerIncl fun _ : Fin (k + 1) ↦ ⦋1⦌).map g (Fin.natAdd (k + 1) 0) ≫
              _ = _ ≫ (MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).map g (Fin.natAdd k 0)
          exact map_comp_eqToHom_of_eq ((Fin.addCases_right (m := k + 1) (n := 1)
            (motive := fun _ ↦ MultiSimplex 1 ⥤ SimplexCategory) 0).trans
              (Fin.addCases_right (m := k) (n := 1)
                (motive := fun _ ↦ MultiSimplex 1 ⥤ SimplexCategory) 0).symm) g _ _

variable {X : MultiSimplicialSpace.{u} (k + 1 + 1)} {c : X.Object}

/-- A map collapsing the first direction factors through one of its ends. -/
theorem exists_factor_of_first {p : MultiSimplex (k + 1 + 1)} {q : MultiSimplex (k + 1)}
    (f : p ⟶ (MultiSimplex.cons (k + 1)).obj (⦋1⦌, q)) {e : Fin 2}
    (hf : f 0 = SimplexCategory.const (p 0) ⦋1⦌ e) :
    ∃ g : p ⟶ (MultiSimplex.cons (k + 1)).obj (⦋0⦌, q),
      g ≫ (MultiSimplex.cons (k + 1)).map (X := (⦋0⦌, q)) (Y := (⦋1⦌, q))
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ e, 𝟙 q) = f := by
  refine ⟨Fin.cases (motive := fun i ↦ p i ⟶ (MultiSimplex.cons (k + 1)).obj (⦋0⦌, q) i)
    (SimplexCategory.const (p 0) ⦋0⦌ 0) fun i ↦ f i.succ, funext fun i ↦ ?_⟩
  cases i using Fin.cases with
  | zero => exact hf.symm
  | succ i => exact Category.comp_id (f i.succ)

/-- The degeneracies of an identity are those of its object. -/
theorem degenerate_identity_val (p : MultiSimplex (k + 1)) :
    (degenerate (identity c) p).1 = degenerate c ((MultiSimplex.cons (k + 1)).obj (⦋1⦌, p)) :=
  map_degenerate_self c _

/-- A cell lies in the endomorphisms when both its ends are constant at the object. -/
theorem mem_homSubcomplex_iff_forall {q : MultiSimplex (k + 1)} {m : SimplexCategoryᵒᵖ}
    (σ : (X.obj (op ((MultiSimplex.cons (k + 1)).obj (⦋1⦌, q)))).obj m) :
    σ ∈ (homSubcomplex c c q).obj m ↔ ∀ e : Fin 2,
      ((X.slice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ e).op).app (op q)).app m σ ∈
        (SSet.Subcomplex.ofSimplex (objectSimplex c q)).obj m := by
  have e₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2) := by decide
  have e₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (0 : Fin 2) := by decide
  rw [Fin.forall_fin_two, e₀, e₁]
  rfl

/-- A cell is a `(k + 1)`-fold loop when, read with the first direction apart, it is an
endomorphism and a `k`-fold loop at the identity. -/
theorem mem_loops_succ_iff {j : MultiSimplex 1} {m : SimplexCategoryᵒᵖ}
    (σ : (X.obj (op ((MultiSimplex.cons (k + 1)).obj
      (⦋1⦌, (MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j)))).obj m) :
    (X.map ((innerInclSuccIso k).hom.app j).op).app m σ ∈
        (loopsSubcomplex (k := k + 1) (n := 1) X c j).obj m ↔
      ∃ h : σ ∈ (homSubcomplex c c ((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j)).obj m,
        (⟨σ, h⟩ : ((Hom c c).obj (op ((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j))).obj m) ∈
          (loopsSubcomplex (k := k) (n := 1) (Hom c c) (identity c) j).obj m := by
  let q := (MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j
  let ε := (innerInclSuccIso k).app j
  have hres : ∀ {p : MultiSimplex (k + 1 + 1)}
      (f : p ⟶ (MultiSimplex.innerIncl fun _ : Fin (k + 1) ↦ ⦋1⦌).obj j),
      (X.map f.op).app m ((X.map ε.hom.op).app m σ) = (X.map (f ≫ ε.hom).op).app m σ := fun f ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp ε.hom.op f.op) m) σ).symm
  have hcoll : ∀ {p : MultiSimplex (k + 1 + 1)}
      (f : p ⟶ (MultiSimplex.innerIncl fun _ : Fin (k + 1) ↦ ⦋1⦌).obj j),
      CollapsesOuter (k := k + 1) (n := 1) f ↔
        ∃ (i : Fin (k + 1)) (e : Fin (((MultiSimplex.cons (k + 1)).obj (⦋1⦌, q)
          (Fin.castAdd 1 i)).len + 1)),
          (f ≫ ε.hom) (Fin.castAdd 1 i) = SimplexCategory.const _ _ e := fun {p} f ↦ by
    constructor
    · rintro ⟨i, e, he⟩
      refine ⟨i, (ε.hom (Fin.castAdd 1 i)).toOrderHom e, ?_⟩
      rw [Pi.comp_apply, he]
      rfl
    · rintro ⟨i, e, he⟩
      refine ⟨i, (ε.inv (Fin.castAdd 1 i)).toOrderHom e, ?_⟩
      have h : f = (f ≫ ε.hom) ≫ ε.inv := by
        rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [h, Pi.comp_apply, he]
      rfl
  refine mem_loopsSubcomplex_iff_const.trans ⟨fun h ↦ ?_, fun ⟨hσ, h⟩ p f hf ↦ ?_⟩
  · have hall : ∀ {p : MultiSimplex (k + 1 + 1)} (g : p ⟶ (MultiSimplex.cons (k + 1)).obj (⦋1⦌, q))
        (i : Fin (k + 1))
        (e : Fin (((MultiSimplex.cons (k + 1)).obj (⦋1⦌, q) (Fin.castAdd 1 i)).len + 1)),
        g (Fin.castAdd 1 i) = SimplexCategory.const _ _ e →
          (X.map g.op).app m σ =
            (X.obj (op p)).map (SimplexCategory.const m.unop ⦋0⦌ 0).op (degenerate c p) := by
      intro p g i e he
      have hg : (g ≫ ε.inv) ≫ ε.hom = g := by
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      have h' := h p (g ≫ ε.inv) ((hcoll _).2 ⟨i, e, by rw [hg]; exact he⟩)
      exact (congrArg (fun u ↦ (X.map (Quiver.Hom.op u)).app m σ) hg.symm).trans
        ((hres _).symm.trans h')
    have hends : ∀ e : Fin 2,
        ((X.slice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ e).op).app (op q)).app m σ ∈
          (SSet.Subcomplex.ofSimplex (objectSimplex c q)).obj m := fun e ↦
      (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const _ _ 0,
        (hall ((MultiSimplex.cons (k + 1)).map (X := (⦋0⦌, q)) (Y := (⦋1⦌, q))
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ e, 𝟙 q)) 0 e rfl).symm⟩
    refine ⟨(mem_homSubcomplex_iff_forall σ).2 hends,
      mem_loopsSubcomplex_iff_const.2 fun p f ⟨i, e, he⟩ ↦ Subtype.ext ?_⟩
    refine (hall ((MultiSimplex.cons (k + 1)).map (X := (⦋1⦌, p)) (Y := (⦋1⦌, q)) (𝟙 _, f))
      i.succ e he).trans ?_
    exact congrArg ((X.obj _).map _) (degenerate_identity_val p).symm
  · obtain ⟨i, e, he⟩ := (hcoll f).1 hf
    refine (hres f).trans ?_
    generalize f ≫ ε.hom = g at he
    cases i using Fin.cases with
    | zero =>
      obtain ⟨g', rfl⟩ := exists_factor_of_first (e := e) g he
      let d := (MultiSimplex.cons (k + 1)).map (X := (⦋0⦌, q)) (Y := (⦋1⦌, q))
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ e, 𝟙 q)
      obtain ⟨a, ha⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1
        ((mem_homSubcomplex_iff_forall σ).1 hσ e)
      obtain rfl : a = SimplexCategory.const _ _ 0 := Subsingleton.elim _ _
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp d.op g'.op) m) σ).trans ?_
      refine (congrArg ((X.map g'.op).app m) ha.symm).trans ?_
      refine (NatTrans.naturality_apply (X.map g'.op) _ _).trans ?_
      exact congrArg ((X.obj (op p)).map _) (map_degenerate_self c g')
    | succ i =>
      let r : MultiSimplex (k + 1) := fun l ↦ p l.succ
      let g₀ : p ⟶ (MultiSimplex.cons (k + 1)).obj (⦋1⦌, r) :=
        Fin.cases (motive := fun l ↦ p l ⟶ (MultiSimplex.cons (k + 1)).obj (⦋1⦌, r) l)
          (g 0) fun l ↦ 𝟙 (p l.succ)
      let g₁ : r ⟶ q := fun l ↦ g l.succ
      have hg : g₀ ≫ (MultiSimplex.cons (k + 1)).map (X := (⦋1⦌, r)) (Y := (⦋1⦌, q)) (𝟙 _, g₁) =
          g := funext fun l ↦ by
        cases l using Fin.cases with
        | zero => exact Category.comp_id (g 0)
        | succ l => exact Category.id_comp (g l.succ)
      have h' := congrArg Subtype.val (mem_loopsSubcomplex_iff_const.1 h r g₁ ⟨i, e, he⟩)
      rw [← hg]
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp _ g₀.op) m) σ).trans ?_
      refine (congrArg ((X.map g₀.op).app m) h').trans ?_
      refine (NatTrans.naturality_apply (X.map g₀.op) _ _).trans ?_
      refine congrArg ((X.obj (op p)).map _) (Eq.trans ?_ (map_degenerate_self c g₀))
      exact congrArg ((X.map g₀.op).app (op ⦋0⦌)) (degenerate_identity_val r)

/-- The loops at the identity of the endomorphisms, as loops in one more direction. -/
def loopsOfHom (X : MultiSimplicialSpace.{u} (k + 1 + 1)) (c : X.Object) :
    loops (k := k) (n := 1) (Hom c c) (identity c) ⟶ loops (k := k + 1) (n := 1) X c where
  app j := SSet.Subcomplex.lift (B := loopsSubcomplex (k := k + 1) (n := 1) X c j.unop)
    ((loopsSubcomplex (k := k) (n := 1) (Hom c c) (identity c) j.unop).ι ≫
      (homι c c).app _ ≫ X.map ((innerInclSuccIso k).hom.app j.unop).op)
    (by rintro m _ ⟨σ, rfl⟩; exact (mem_loops_succ_iff σ.1.1).2 ⟨σ.1.2, σ.2⟩)
  naturality {j j'} g := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext ?_
    change (X.map _).app m ((X.map _).app m σ.1.1) = (X.map _).app m ((X.map _).app m σ.1.1)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp _ _) m) σ.1.1).symm.trans
      (Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp _ _) m) σ.1.1))
    exact congrArg (fun a ↦ (X.map a).app m σ.1.1)
      (congrArg Quiver.Hom.op ((innerInclSuccIso k).hom.naturality g.unop).symm)

/-- Loops in `k + 1` directions are loops in `k` directions of the endomorphisms. -/
theorem isIso_loopsOfHom (X : MultiSimplicialSpace.{u} (k + 1 + 1)) (c : X.Object) :
    IsIso (loopsOfHom X c) := by
  suffices ∀ j m, IsIso (((loopsOfHom X c).app j).app m) from
    have : ∀ j, IsIso ((loopsOfHom X c).app j) := fun j ↦ NatIso.isIso_of_isIso_app _
    NatIso.isIso_of_isIso_app _
  intro j m
  let ε := (innerInclSuccIso k).app j.unop
  have hinv : ∀ x, (X.map ε.inv.op).app m ((X.map ε.hom.op).app m x) = x := fun x ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app ((X.mapIso ε.op).hom_inv_id) m) x
  have hinv' : ∀ x, (X.map ε.hom.op).app m ((X.map ε.inv.op).app m x) = x := fun x ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app ((X.mapIso ε.op).inv_hom_id) m) x
  rw [isIso_iff_bijective]
  refine ⟨fun σ τ h ↦ Subtype.ext (Subtype.ext ?_), fun τ ↦ ?_⟩
  · exact (hinv σ.1.1).symm.trans
      ((congrArg ((X.map ε.inv.op).app m) (congrArg Subtype.val h)).trans (hinv τ.1.1))
  · have h : (X.map ε.hom.op).app m ((X.map ε.inv.op).app m τ.1) ∈
        (loopsSubcomplex (k := k + 1) (n := 1) X c j.unop).obj m :=
      Eq.mpr (congrArg (· ∈ (loopsSubcomplex (k := k + 1) (n := 1) X c j.unop).obj m) (hinv' τ.1))
        τ.2
    obtain ⟨h₁, h₂⟩ := (mem_loops_succ_iff _).1 h
    exact ⟨⟨⟨_, h₁⟩, h₂⟩, Subtype.ext (hinv' τ.1)⟩

/-- A map of loops in `k + 1` directions is the map of loops of its maps of endomorphisms. -/
theorem loopsOfHom_naturality {Y : MultiSimplicialSpace.{u} (k + 1 + 1)} (F : X ⟶ Y) :
    loopsOfHom X c ≫ loopsMapTo (k := k + 1) (n := 1) F (rfl : Object.map F c = _) =
      loopsMapTo (k := k) (n := 1) (mapHom F c c)
          (Subtype.ext (map_degenerate F c _) :
            Object.map (mapHom F c c) (identity c) = identity (Object.map F c)) ≫
        loopsOfHom Y (Object.map F c) :=
  NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
    Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app (F.naturality _) m) σ.1.1))

end Canon.MultiSimplicialSpace
