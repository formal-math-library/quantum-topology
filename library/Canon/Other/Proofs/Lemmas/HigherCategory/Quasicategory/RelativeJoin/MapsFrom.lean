import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.RelativeJoin.Cylinder
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Natural families of maps on cylinders

The maps out of the cylinders over the joins of simplices form a simplicial set. Its restriction
to maps on the parts given at a stage is a trivial fibration, so natural families on the parts
extend to natural families on the cylinders, keeping prescribed ones.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace Canon.RelativeJoin

/-- The simplicial set of maps out of a cosimplicial simplicial set. -/
abbrev mapsFrom (C : SimplexCategory ⥤ SSet.{0}) (Y : SSet.{u}) : SSet.{u} :=
  (C ⋙ SSet.uliftFunctor.{u, 0}).op ⋙ yoneda.obj Y

/-- A cosimplicial family of subcomplexes as a cosimplicial simplicial set. -/
def subFunctor (C : SimplexCategory ⥤ SSet.{0}) (S : ∀ a, (C.obj a).Subcomplex)
    (hS : ∀ {a b} (f : a ⟶ b), S a ≤ (S b).preimage (C.map f)) : SimplexCategory ⥤ SSet.{0} where
  obj a := S a
  map f :=
    { app := fun k ↦ ↾fun x ↦ ⟨(C.map f).app k x.1, hS f k x.2⟩
      naturality := fun _ _ g ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        Subtype.ext (NatTrans.naturality_apply (C.map f) g x.1) }
  map_id a := NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app (C.map_id a) k) x.1))
  map_comp f g := NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app (C.map_comp f g) k) x.1))

/-- Restriction to a cosimplicial family of subcomplexes. -/
def restrictMaps (C : SimplexCategory ⥤ SSet.{0}) (S : ∀ a, (C.obj a).Subcomplex)
    (hS : ∀ {a b} (f : a ⟶ b), S a ≤ (S b).preimage (C.map f)) (Y : SSet.{u}) :
    mapsFrom C Y ⟶ mapsFrom (subFunctor C S hS) Y where
  app a := ↾fun g ↦ SSet.uliftFunctor.{u, 0}.map (S a.unop).ι ≫ g
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦
    NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

variable {n : ℕ}

theorem monotone_mapPos {a b : SimplexCategory} (f : a ⟶ b) :
    Monotone (Pos.mapPos (n := n) f) :=
  fun _ _ h ↦ Pos.mapPos_mono f h

variable (n) in
/-- The cylinders as a cosimplicial simplicial set. -/
def cylinders : SimplexCategory ⥤ SSet.{0} where
  obj a := nerve (Pos a.len n)
  map f := nerveMap (monotone_mapPos f).functor
  map_id a := NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    chain_ext fun l ↦ by
      show Pos.mapPos (𝟙 a) (vert x l) = vert x l
      cases vert x l <;> rfl)
  map_comp f g := NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    chain_ext fun l ↦ by
      show Pos.mapPos (f ≫ g) (vert x l) = Pos.mapPos g (Pos.mapPos f (vert x l))
      cases vert x l <;> rfl)

/-- A chain moved along a monotone map of the left part. -/
abbrev moveChain {a b : SimplexCategory} (f : a ⟶ b) {k : SimplexCategoryᵒᵖ}
    (x : Chain a.len n k) : Chain b.len n k :=
  ((cylinders n).map f).app k x

theorem vert_moveChain {a b : SimplexCategory} (f : a ⟶ b) {k : SimplexCategoryᵒᵖ}
    (x : Chain a.len n k) (l : Fin (k.unop.len + 1)) :
    vert (moveChain f x) l = Pos.mapPos f (vert x l) :=
  rfl

theorem moveChain_comp {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c)
    {k : SimplexCategoryᵒᵖ} (x : Chain a.len n k) :
    moveChain (f ≫ g) x = moveChain g (moveChain f x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app ((cylinders n).map_comp f g) k) x

/-- A chain is fixed by a map which fixes the left coordinates of its upper vertices. -/
theorem moveChain_eq_self {a : SimplexCategory} (f : a ⟶ a) {k : SimplexCategoryᵒᵖ}
    (x : Chain a.len n k)
    (h : ∀ l j i e, vert x l = .up j i e → f.toOrderHom j = j) : moveChain f x = x :=
  chain_ext fun l ↦ by
    rw [vert_moveChain]
    cases hl : vert x l with
    | up j i e => exact congrArg (Pos.up · i e) (h l j i e hl)
    | bot i => rfl

/-- A face of a simplex has a retraction. -/
theorem exists_retraction {k : ℕ} (j : Fin (k + 2)) :
    ∃ r : ⦋k + 1⦌ ⟶ ⦋k⦌, SimplexCategory.δ j ≫ r = 𝟙 _ := by
  induction j using Fin.lastCases with
  | last =>
    exact ⟨SimplexCategory.σ (Fin.last k), SimplexCategory.δ_comp_σ_succ' (by simp)⟩
  | cast j => exact ⟨SimplexCategory.σ j, SimplexCategory.δ_comp_σ_self⟩

/-- The chosen retraction of a face. -/
noncomputable def retraction {k : ℕ} (j : Fin (k + 2)) : ⦋k + 1⦌ ⟶ ⦋k⦌ :=
  (exists_retraction j).choose

theorem δ_retraction {k : ℕ} (j : Fin (k + 2)) :
    SimplexCategory.δ j ≫ retraction j = 𝟙 _ :=
  (exists_retraction j).choose_spec

theorem retraction_δ_apply {k : ℕ} {j c : Fin (k + 2)} (h : c ≠ j) :
    (SimplexCategory.δ j).toOrderHom ((retraction j).toOrderHom c) = c := by
  obtain ⟨c', rfl⟩ := (Fin.eq_self_or_eq_succAbove j c).resolve_left h
  exact congrArg (SimplexCategory.δ j).toOrderHom
    (congrArg (fun f : ⦋k⦌ ⟶ ⦋k⦌ ↦ f.toOrderHom c') (δ_retraction j))

theorem moveChain_retraction_δ {k : ℕ} {j : Fin (k + 2)} {l : SimplexCategoryᵒᵖ}
    (x : Chain (k + 1) n l) (hx : x ∈ (missCoord (k + 1) n j).obj l) :
    moveChain (a := ⦋k⦌) (b := ⦋k + 1⦌) (SimplexCategory.δ j)
      (moveChain (a := ⦋k + 1⦌) (b := ⦋k⦌) (retraction j) x) = x := by
  rw [← moveChain_comp]
  exact moveChain_eq_self _ x fun i c v e h ↦ retraction_δ_apply fun h' ↦ hx i v e (h' ▸ h)

variable (P : Fin 3 → ∀ m, (nerve (Pos m n)).Subcomplex)
  (hP : ∀ i {a b : SimplexCategory} (f : a ⟶ b),
    P i a.len ≤ (P i b.len).preimage ((cylinders n).map f))

/-- The union of the parts of a stage. -/
def stageParts (a : SimplexCategory) : ((cylinders n).obj a).Subcomplex := ⨆ i, P i a.len

include hP in
theorem stageParts_le {a b : SimplexCategory} (f : a ⟶ b) :
    stageParts P a ≤ (stageParts P b).preimage ((cylinders n).map f) :=
  iSup_le fun i ↦ (hP i f).trans fun k _ hx ↦ le_iSup (fun i ↦ P i b.len) i k hx

/-- Restriction of maps on cylinders to the parts of a stage is a trivial fibration. -/
theorem rlp_restrictMaps
    (hlow : ∀ m k (x : Chain m n k), (∀ l, Pos.IsBottom (vert x l)) → x ∈ (P 1 m).obj k)
    (hD : ∀ (m : ℕ) (ι : Type) (c : ι → Fin (m + 1)),
      NerveInsertion.Data Pos.IsBottom Pos.IsMid
        (⨆ i : Fin 3 ⊕ ι, Sum.elim (fun i ↦ P i m) (fun i ↦ missCoord m n (c i)) i :
          (nerve (Pos m n)).Subcomplex))
    (T : SSet.{u}) [SSet.Quasicategory T] :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (restrictMaps (cylinders n) (stageParts P) (stageParts_le P hP) T) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  refine ⟨fun {f v} sq ↦ ?_⟩
  let v₀ : SSet.uliftFunctor.{u, 0}.obj (stageParts P ⦋m⦌ : SSet.{0}) ⟶ T := SSet.yonedaEquiv v
  let vals : ∀ (i : Fin 3) (k : SimplexCategoryᵒᵖ) (x : Chain m n k),
      x ∈ (P i m).obj k → T.obj k := fun i k x hx ↦
    v₀.app k ⟨⟨x, le_iSup (fun i ↦ P i m) i k hx⟩⟩
  have hvals : ∀ i {k k'} (g : k ⟶ k') x hx,
      vals i k' ((nerve _).map g x) ((P i m).map g hx) = T.map g (vals i k x hx) :=
    fun i k k' g x hx ↦ NatTrans.naturality_apply v₀ g ⟨⟨x, _⟩⟩
  have hvals_congr : ∀ i k (x x' : Chain m n k), x = x' → ∀ h h',
      vals i k x h = vals i k x' h' := by
    rintro i k x _ rfl h h'
    rfl
  have hfinish : ∀ g : SSet.uliftFunctor.{u, 0}.obj (nerve (Pos m n)) ⟶ T,
      (∀ i k x (hx : x ∈ (P i m).obj k), g.app k ⟨x⟩ = vals i k x hx) →
      (SSet.yonedaEquiv (n := ⦋m⦌) (X := mapsFrom (cylinders n) T)).symm g ≫
        restrictMaps (cylinders n) (stageParts P) (stageParts_le P hP) T = v := fun g hg ↦ by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp]
    refine (congrArg ((restrictMaps (cylinders n) (stageParts P) (stageParts_le P hP) T).app _)
      (Equiv.apply_symm_apply _ g)).trans ?_
    refine NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨x, hx⟩⟩ ↦ ?_)
    by_contra hne
    exact notMem_iSup (P := fun i ↦ P i m).2 (fun i hi ↦ hne (hg i k x hi)) hx
  obtain _ | k := m
  · obtain ⟨g₀, hg₀⟩ := NerveExtension.exists_glue
      (fun i : Fin 3 ⊕ PEmpty ↦ Sum.elim (fun i ↦ P i 0) (fun i ↦ missCoord 0 n i.elim) i)
      (fun i l x hx ↦ match i, hx with | .inl i, hx => vals i l x hx)
      (fun i l l' g x hx ↦ match i, hx with | .inl i, hx => hvals i g x hx)
      (fun i j l x hi hj ↦ match i, j, hi, hj with | .inl i, .inl j, hi, hj => rfl)
    obtain ⟨g, rfl⟩ := NerveExtension.exists_extension (hD 0 PEmpty fun i ↦ i.elim) g₀
    exact ⟨⟨⟨_, SSet.boundary.hom_ext₀, hfinish g fun i l x hx ↦ hg₀ (.inl i) l x hx⟩⟩⟩
  let B : ∀ {a : SimplexCategory} (α : a ⟶ ⦋k + 1⦌), (∃ j, ∀ i, α.toOrderHom i ≠ j) →
      (SSet.uliftFunctor.{u, 0}.obj (nerve (Pos a.len n)) ⟶ T) := fun {a} α h ↦
    f.app (op a) ⟨SSet.stdSimplex.objEquiv.symm α, fun hs ↦
      h.elim fun j hj ↦ (hs j).elim fun i hi ↦ hj i hi⟩
  have hB : ∀ {a b : SimplexCategory} (g : a ⟶ b) (α : b ⟶ ⦋k + 1⦌) (hα)
      (α' : a ⟶ ⦋k + 1⦌) (hα'), g ≫ α = α' → ∀ l (x : Chain a.len n l),
      (B α hα).app l ⟨moveChain g x⟩ = (B α' hα').app l ⟨x⟩ := by
    rintro a b g α hα _ hα' rfl l x
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (NatTrans.naturality_apply f g.op ⟨SSet.stdSimplex.objEquiv.symm α, fun hs ↦
        hα.elim fun j hj ↦ (hs j).elim fun i hi ↦ hj i hi⟩) l) ⟨x⟩).symm
  have hBv : ∀ {a : SimplexCategory} (α : a ⟶ ⦋k + 1⦌) (hα) i l (x : Chain a.len n l)
      (hx : x ∈ (P i a.len).obj l),
      (B α hα).app l ⟨x⟩ = vals i l (moveChain α x) (hP i α l hx) := fun {a} α hα i l x hx ↦ by
    let s : (Δ[k + 1] : SSet.{u}).obj (op a) := SSet.stdSimplex.objEquiv.symm α
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op a))
      ⟨s, fun hs ↦ hα.elim fun j hj ↦ (hs j).elim fun i hi ↦ hj i hi⟩
    have h₂ : v.app (op a) s =
        (mapsFrom (subFunctor (cylinders n) (stageParts P) (stageParts_le P hP)) T).map α.op
          (SSet.yonedaEquiv v) := by
      refine Eq.trans ?_ (NatTrans.naturality_apply v α.op
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k + 1⦌)))
      exact congrArg (v.app (op a))
        (SSet.stdSimplex.objEquiv.injective (Category.comp_id α).symm)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (h₁.trans h₂) l)
      ⟨⟨x, le_iSup (fun i ↦ P i a.len) i l hx⟩⟩
  have hδ : ∀ j : Fin (k + 2), ∃ c, ∀ i, (SimplexCategory.δ j).toOrderHom i ≠ c :=
    fun j ↦ ⟨j, fun i ↦ Fin.succAbove_ne j i⟩
  let w : ∀ (j : Fin (k + 2)) (l : SimplexCategoryᵒᵖ), Chain (k + 1) n l → T.obj l :=
    fun j l x ↦ (B (SimplexCategory.δ j) (hδ j)).app l
      ⟨moveChain (a := ⦋k + 1⦌) (b := ⦋k⦌) (retraction j) x⟩
  have hwv : ∀ j i l x (_ : x ∈ (missCoord (k + 1) n j).obj l) (hx : x ∈ (P i (k + 1)).obj l),
      w j l x = vals i l x hx := fun j i l x hj hx ↦ by
    refine (hBv _ (hδ j) i l _ (hP i (retraction j) l hx)).trans ?_
    exact hvals_congr i l _ x (moveChain_retraction_δ x hj)
      (hP i (a := ⦋k⦌) (b := ⦋k + 1⦌) (SimplexCategory.δ j) l (hP i (retraction j) l hx)) hx
  have hww : ∀ i j l x, x ∈ (missCoord (k + 1) n i).obj l →
      x ∈ (missCoord (k + 1) n j).obj l → w i l x = w j l x := by
    intro i j l x hi hj
    by_cases hij : i = j
    · rw [hij]
    by_cases hb : ∀ t, Pos.IsBottom (vert x t)
    · rw [hwv i 1 l x hi (hlow _ _ x hb), hwv j 1 l x hj (hlow _ _ x hb)]
    obtain ⟨t, ht⟩ := not_forall.1 hb
    obtain ⟨c, v', e, hc⟩ : ∃ c v' e, vert x t = .up c v' e := by
      cases hv : vert x t with
      | up c v' e => exact ⟨c, v', e, rfl⟩
      | bot v' => exact absurd (hv ▸ trivial) ht
    obtain ⟨a, rfl⟩ := (Fin.eq_self_or_eq_succAbove i j).resolve_left (Ne.symm hij)
    obtain _ | k := k
    · exact absurd (Subsingleton.elim (α := Fin 1) _ _)
        (show ((retraction i).toOrderHom c) ≠ a from fun h ↦ hj t v' e (by
          rw [hc, ← h]
          exact congrArg (Pos.up · v' e) (retraction_δ_apply fun h' ↦ hi t v' e (hc.trans
            (congrArg (Pos.up · v' e) h'))).symm))
    let β : ⦋k⦌ ⟶ ⦋k + 2⦌ := SimplexCategory.δ a ≫ SimplexCategory.δ i
    let y : Chain k n l := moveChain (retraction i ≫ retraction a) x
    have hy : moveChain β y = x := by
      rw [← moveChain_comp]
      refine moveChain_eq_self _ x fun t c v e h ↦ ?_
      show i.succAbove (a.succAbove ((retraction a).toOrderHom ((retraction i).toOrderHom c))) = c
      have hci : c ≠ i := fun h' ↦ hi t v e (h' ▸ h)
      have hca : (retraction i).toOrderHom c ≠ a := fun h' ↦ hj t v e (by
        rw [h, ← h']
        exact congrArg (Pos.up · v e) (retraction_δ_apply hci).symm)
      rw [show a.succAbove ((retraction a).toOrderHom ((retraction i).toOrderHom c)) =
        (retraction i).toOrderHom c from retraction_δ_apply hca]
      exact retraction_δ_apply hci
    have hβ : ∀ q : Fin (k + 3), (∀ t, β.toOrderHom t ≠ q) →
        (β ≫ retraction q) ≫ SimplexCategory.δ q = β := fun q hq ↦
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦ retraction_δ_apply (hq t)))
    have hβi : ∀ t, β.toOrderHom t ≠ i := fun t ↦ Fin.succAbove_ne i _
    have hβj : ∀ t, β.toOrderHom t ≠ i.succAbove a := fun t h ↦
      Fin.succAbove_ne a _ (Fin.succAbove_right_injective h)
    have key : ∀ q, (hq : ∀ t, β.toOrderHom t ≠ q) → w q l x = (B β ⟨q, hq⟩).app l ⟨y⟩ := by
      intro q hq
      have e := congrArg (moveChain (a := ⦋k + 2⦌) (b := ⦋k + 1⦌) (retraction q)) hy
      rw [← moveChain_comp] at e
      show (B (SimplexCategory.δ q) (hδ q)).app l
        ⟨moveChain (a := ⦋k + 2⦌) (b := ⦋k + 1⦌) (retraction q) x⟩ = _
      rw [← e]
      exact hB _ (SimplexCategory.δ q) (hδ q) β ⟨q, hq⟩ (hβ q hq) l y
    rw [key i hβi, key _ hβj]
  obtain ⟨g₀, hg₀⟩ := NerveExtension.exists_glue
    (fun i : Fin 3 ⊕ Fin (k + 2) ↦
      Sum.elim (fun i ↦ P i (k + 1)) (fun i ↦ missCoord (k + 1) n i) i)
    (fun i l x hx ↦ match i, hx with
      | .inl i, hx => vals i l x hx
      | .inr j, _ => w j l x)
    (fun i l l' g x hx ↦ match i, hx with
      | .inl i, hx => hvals i g x hx
      | .inr j, _ =>
        NatTrans.naturality_apply (B (SimplexCategory.δ j) (hδ j)) g
          ⟨moveChain (a := ⦋k + 1⦌) (b := ⦋k⦌) (retraction j) x⟩)
    (fun i j l x hi hj ↦ match i, j, hi, hj with
      | .inl _, .inl _, _, _ => rfl
      | .inl i, .inr j, hi, hj => (hwv j i l x hj hi).symm
      | .inr i, .inl j, hi, hj => hwv i j l x hi hj
      | .inr i, .inr j, hi, hj => hww i j l x hi hj)
  obtain ⟨g, rfl⟩ := NerveExtension.exists_extension (hD (k + 1) (Fin (k + 2)) id) g₀
  refine ⟨⟨⟨_, ?_, hfinish g fun i l x hx ↦ hg₀ (.inl i) l x hx⟩⟩⟩
  refine SSet.boundary.hom_ext fun j ↦ SSet.yonedaEquiv.injective ?_
  refine NatTrans.ext (funext fun l ↦ ConcreteCategory.hom_ext _ _ fun ⟨x⟩ ↦ ?_)
  have hmem : moveChain (a := ⦋k⦌) (b := ⦋k + 1⦌) (SimplexCategory.δ j) x ∈
      (missCoord (k + 1) n j).obj l := fun t v e h ↦ by
    change Pos.mapPos (a := ⦋k⦌) (b := ⦋k + 1⦌) (SimplexCategory.δ j) (vert (n := n) (m := k) x t) =
      _ at h
    cases hv : vert (n := n) (m := k) x t with
    | up c v' e' =>
      rw [hv] at h
      exact Fin.succAbove_ne j c (Pos.up.inj h).1
    | bot v' => rw [hv] at h; exact nomatch h
  refine Eq.trans ?_ ((hg₀ (.inr j) l _ hmem).trans ?_)
  · rfl
  · have e : moveChain (a := ⦋k + 1⦌) (b := ⦋k⦌) (retraction j)
        (moveChain (a := ⦋k⦌) (b := ⦋k + 1⦌) (SimplexCategory.δ j) x) = x := by
      refine (moveChain_comp (a := ⦋k⦌) (b := ⦋k + 1⦌) (c := ⦋k⦌) _ _ x).symm.trans ?_
      rw [δ_retraction]
      exact moveChain_eq_self (a := ⦋k⦌) _ x fun _ _ _ _ _ ↦ rfl
    refine (congrArg (fun y ↦ (B (SimplexCategory.δ j) (hδ j)).app l ⟨y⟩) e).trans ?_
    rfl

theorem firstParts_le (i : Fin 3) {a b : SimplexCategory} (f : a ⟶ b) :
    firstParts a.len n i ≤ (firstParts b.len n i).preimage ((cylinders n).map f) := by
  intro k x hx
  match i with
  | 0 =>
    intro l h
    refine hx l ?_
    change Pos.IsBottom (Pos.mapPos f (vert x l)) at h
    revert h
    cases vert x l <;> exact id
  | 1 =>
    intro l h
    refine hx l ?_
    change Pos.IsLevelZero (Pos.mapPos f (vert x l)) at h
    revert h
    cases vert x l <;> exact id
  | 2 =>
    obtain ⟨i, hi⟩ := hx
    refine ⟨i, fun l h ↦ hi l ?_⟩
    change (Pos.mapPos f (vert x l)).value = i at h
    revert h
    cases vert x l <;> exact id

theorem secondParts_le (i : Fin 3) {a b : SimplexCategory} (f : a ⟶ b) :
    secondParts a.len n i ≤ (secondParts b.len n i).preimage ((cylinders n).map f) := by
  match i with
  | 0 => exact firstParts_le 0 f
  | 1 => exact firstParts_le 1 f
  | 2 =>
    intro k x hx
    obtain ⟨i, hi⟩ := hx
    refine ⟨i, fun l ↦ ?_⟩
    have := hi l
    show ¬ Pos.IsLevelZero (Pos.mapPos f (vert x l)) → (Pos.mapPos f (vert x l)).value ≠ i
    revert this
    cases vert x l <;> exact id

theorem mem_lowChains_of_bottom {m : ℕ} {k : SimplexCategoryᵒᵖ} {x : Chain m n k}
    (h : ∀ l, Pos.IsBottom (vert x l)) : x ∈ (lowChains m n).obj k := fun l ↦
  not_isLevelZero_of_isBottom_le (h l) le_rfl

variable (Y : SSet.{u}) [SSet.Quasicategory Y]

/-- The first stage: natural families on the parts extend. -/
theorem rlp_restrictMaps_firstParts :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (restrictMaps (cylinders n)
      (stageParts fun i m ↦ firstParts m n i)
      (stageParts_le (fun i m ↦ firstParts m n i) firstParts_le) Y) :=
  rlp_restrictMaps (fun i m ↦ firstParts m n i) firstParts_le
    (fun _ _ _ h ↦ mem_lowChains_of_bottom h) (fun _ _ c ↦ firstParts_data c) Y

/-- The second stage: natural families on the parts extend. -/
theorem rlp_restrictMaps_secondParts :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (restrictMaps (cylinders n)
      (stageParts fun i m ↦ secondParts m n i)
      (stageParts_le (fun i m ↦ secondParts m n i) secondParts_le) Y) :=
  rlp_restrictMaps (fun i m ↦ secondParts m n i) secondParts_le
    (fun _ _ _ h ↦ mem_lowChains_of_bottom h) (fun _ _ c ↦ secondParts_data c) Y

end Canon.RelativeJoin
