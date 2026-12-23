import Canon.Other.Proofs.Lemmas.HigherCategory.FactorizationHomology.GridFamily
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.Boundary
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.TrivialFibrationHomotopy

/-!
# Simplices of little discs which are grids over chains of multi-simplices

Pairs of a simplex of little discs and a chain of multi-simplices, with all values of the simplex
products of configurations of intervals over the chain, lie over multi-simplices by a trivial
fibration: a boundary is filled because these products are closed under composition and form
contractible spaces.

## Main definitions

* `Canon.LittleDiscs.gridPart`, with `Canon.GridDiscs.toGridPart`

## Main results

* `Canon.LittleDiscs.gridPart_toGamma`
* `Canon.LittleDiscs.rlp_gridPartBase`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)
open SimplicialNerve HornFilling
open SSet.modelCategoryQuillen

namespace Canon.LittleDiscs

variable {n : ℕ}

section gridMaps

variable {A A' B B' C : (MultiSimplex n)ᵒᵖ} {X X' Y Y' Z : SegalGamma} {L : SimplexCategoryᵒᵖ}

theorem gridMaps_congr {f : A ⟶ B} {f' : A' ⟶ B'} (hA : A = A') (hB : B = B') (hf : f ≍ f')
    {hX : X = (SegalGamma.ofSimplices n).obj A} {hY : Y = (SegalGamma.ofSimplices n).obj B}
    (hX' : X' = (SegalGamma.ofSimplices n).obj A') (hY' : Y' = (SegalGamma.ofSimplices n).obj B')
    {φ : (homSpace n X Y).obj L} {φ' : (homSpace n X' Y').obj L} (hφ : φ ≍ φ')
    (h : φ ∈ (gridMaps f X Y hX hY).obj L) : φ' ∈ (gridMaps f' X' Y' hX' hY').obj L := by
  subst hA hB hX hY hX' hY'
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hφ
  exact h

theorem map_heq_of_mem_gridMaps {f : A ⟶ B} {hX : X = (SegalGamma.ofSimplices n).obj A}
    {hY : Y = (SegalGamma.ofSimplices n).obj B} {φ : (homSpace n X Y).obj L}
    (h : φ ∈ (gridMaps f X Y hX hY).obj L) :
    RectilinearFamily.map φ ≍ (SegalGamma.ofSimplices n).map f := by
  subst hX hY
  exact heq_of_eq h.map_eq

theorem comp_mem_gridMaps {f : A ⟶ B} {g : B ⟶ C} {hX : X = (SegalGamma.ofSimplices n).obj A}
    {hY : Y = (SegalGamma.ofSimplices n).obj B} {hZ : Z = (SegalGamma.ofSimplices n).obj C}
    {φ : (homSpace n X Y).obj L} {ψ : (homSpace n Y Z).obj L}
    (hφ : φ ∈ (gridMaps f X Y hX hY).obj L) (hψ : ψ ∈ (gridMaps g Y Z hY hZ).obj L) :
    RectilinearFamily.comp φ ψ ∈ (gridMaps (f ≫ g) X Z hX hZ).obj L := by
  subst hX hY hZ
  exact hφ.comp hψ

end gridMaps

/-- The pairs of a simplex of little discs and a chain of multi-simplices whose vertices are the
sets of tuples of edges and whose values are grids over the arrows of the chain. -/
def gridPart (n : ℕ) : (nerve n ⊗ CategoryTheory.nerve (MultiSimplex n)ᵒᵖ).Subcomplex where
  obj m := {z | ∃ hv : ∀ a, vertexIndex z.1 a =
      (SegalGamma.ofSimplices n).obj ((z.2 : ComposableArrows _ m.unop.len).obj a),
    ∀ a b (hab : a ≤ b) (L : SimplexCategoryᵒᵖ) (p : Chain.{0} a b L),
      (z.1.map (pt a) (pt b)).app L p ∈ (gridMaps
        ((z.2 : ComposableArrows _ m.unop.len).map (homOfLE hab)) _ _ (hv a) (hv b)).obj L}
  map g _ h :=
    ⟨fun a ↦ h.1 (g.unop.toOrderHom a),
      fun _ _ hab L _ ↦ h.2 _ _ (g.unop.toOrderHom.monotone hab) L _⟩

/-- The chain of a simplex in the grid part. -/
noncomputable abbrev gridPartBase (n : ℕ) :
    (gridPart n : SSet.{0}) ⟶ CategoryTheory.nerve (MultiSimplex n)ᵒᵖ :=
  (gridPart n).ι ≫ snd _ _

/-- The simplex of little discs of a simplex in the grid part. -/
noncomputable abbrev gridPartDiscs (n : ℕ) : (gridPart n : SSet.{0}) ⟶ nerve n :=
  (gridPart n).ι ≫ fst _ _

/-- The finite pointed sets under the grid part are the sets of tuples of edges. -/
theorem gridPart_toGamma :
    gridPartDiscs n ≫ toGamma n = gridPartBase n ≫ nerveMap (SegalGamma.ofSimplices n) :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    CategoryTheory.Functor.hext (fun a ↦ z.2.1 a) fun _ _ h ↦
      map_heq_of_mem_gridMaps (z.2.2 _ _ h.le _ _)

/-- The finite pointed sets of a section of the grid part are the sets of tuples of edges. -/
theorem comp_gridPart_toGamma {K : SSet.{0}} (s : K ⟶ (gridPart n : SSet.{0}))
    {b : K ⟶ CategoryTheory.nerve (MultiSimplex n)ᵒᵖ} (hs : s ≫ gridPartBase n = b) :
    (s ≫ gridPartDiscs n) ≫ toGamma n = b ≫ nerveMap (SegalGamma.ofSimplices n) := by
  rw [Category.assoc, gridPart_toGamma, ← Category.assoc, hs]

/-- A vertex of the grid part over every multi-simplex. -/
theorem exists_gridPart_zero
    (c : ComposableArrows (MultiSimplex n)ᵒᵖ 0) :
    ∃ z : (gridPart n : SSet.{0}) _⦋0⦌, z.1.2 = c := by
  let G : CoherentInclusion (LittleDiscs n) (Fin 1) :=
    { obj := fun a ↦ LittleDiscs.of ((SegalGamma.ofSimplices n).obj (c.obj a))
      map := fun {a b} _ L ↦ (Subsingleton.elim a b) ▸ RectilinearFamily.id n _ L.unop.len
      map_restrict := fun {a b} _ _ _ _ ↦ by obtain rfl := Subsingleton.elim a b; rfl
      map_id := fun _ _ ↦ rfl
      map_comp := fun {a b d} _ _ L ↦ by
        obtain rfl := Subsingleton.elim a b
        obtain rfl := Subsingleton.elim a d
        exact (RectilinearFamily.id_comp _).symm }
  refine ⟨⟨(G.simplex (m := op ⦋0⦌) (𝟭 (Fin 1)), c), fun _ ↦ rfl, fun a b hab L p ↦ ?_⟩, rfl⟩
  obtain rfl := Subsingleton.elim (α := Fin 1) a b
  rw [show homOfLE hab = 𝟙 a from Subsingleton.elim _ _]
  erw [c.map_id]
  exact RectilinearFamily.isGrid_id _ _

/-- An edge of the grid part over every map of multi-simplices. -/
theorem exists_gridPart_one
    (c : ComposableArrows (MultiSimplex n)ᵒᵖ 1) :
    ∃ z : (gridPart n : SSet.{0}) _⦋1⦌, z.1.2 = c := by
  obtain ⟨φ, hφ⟩ := RectilinearFamily.exists_isGrid (c.map' 0 1) 0
  let ψ (L : SimplexCategoryᵒᵖ) :=
    φ.comap (ContinuousMap.const (TopologicalSimplex L.unop.len) (stdSimplex.vertex 0))
  let G : CoherentInclusion (LittleDiscs n) (Fin 2) :=
    { obj := fun a ↦ LittleDiscs.of ((SegalGamma.ofSimplices n).obj (c.obj a))
      map := fun {a b} h L ↦ match a, b, h with
        | 0, 0, _ => RectilinearFamily.id n _ L.unop.len
        | 0, 1, _ => ψ L
        | 1, 0, h => absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
        | 1, 1, _ => RectilinearFamily.id n _ L.unop.len
      map_restrict := fun {a b} h _ _ _ ↦ match a, b, h with
        | 0, 0, _ => rfl
        | 0, 1, _ => rfl
        | 1, 0, h => absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
        | 1, 1, _ => rfl
      map_id := fun a _ ↦ match a with
        | 0 => rfl
        | 1 => rfl
      map_comp := fun {a b d} h h' L ↦ by
        have := leOfHom h
        have := leOfHom h'
        fin_cases a <;> fin_cases b <;> fin_cases d <;>
          first
          | exact (RectilinearFamily.id_comp _).symm
          | exact (RectilinearFamily.comp_id _).symm
          | simp_all }
  refine ⟨⟨(G.simplex (m := op ⦋1⦌) (𝟭 (Fin 2)), c), fun _ ↦ rfl, fun a b hab L p ↦ ?_⟩, rfl⟩
  have hid : ∀ a : Fin 2, RectilinearFamily.id n ((SegalGamma.ofSimplices n).obj (c.obj a))
      L.unop.len ∈ (gridMaps (c.map (𝟙 a)) _ _ rfl rfl).obj L := fun a ↦ by
    rw [c.map_id]
    exact RectilinearFamily.isGrid_id _ _
  match a, b, hab with
  | 0, 0, _ => exact hid 0
  | 0, 1, _ => exact hφ.comap _
  | 1, 0, hab => exact absurd hab (by decide)
  | 1, 1, _ => exact hid 1

section boundary

variable {d : ℕ} (g : (∂Δ[d] : SSet.{0}) ⟶ (gridPart n : SSet.{0}))

/-- A face of a boundary given in the grid part, on a set of vertices missing one, takes the
values which are grids over the chain. -/
theorem boundaryFace_mem (c : ComposableArrows (MultiSimplex n)ᵒᵖ d)
    (hc : ∀ {m} (x : (∂Δ[d] : SSet.{0}).obj m), (g.app m x).1.2 =
      (SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone.functor ⋙ c)
    {S : Finset (Fin (d + 1))} (hS : S.Nonempty) (h : ∃ j, j ∉ S) {a b : Fin (d + 1)}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≤ b) {L : SimplexCategoryᵒᵖ} (p : Chain.{0} a b L)
    {X Y : SegalGamma} (hX : X = (SegalGamma.ofSimplices n).obj (c.obj a))
    (hY : Y = (SegalGamma.ofSimplices n).obj (c.obj b)) {φ : (homSpace n X Y).obj L}
    (hφ : ((boundaryFace (g ≫ gridPartDiscs n) hS h).map (pt a) (pt b)).app L p ≍ φ) :
    φ ∈ (gridMaps (c.map (homOfLE hab)) X Y hX hY).obj L := by
  let r := retraction S hS
  let z := g.app (op ⦋d⦌) ⟨SSet.stdSimplex.objEquiv.symm r, retraction_mem_boundary hS h⟩
  have hz : z.1.2 = r.toOrderHom.monotone.functor ⋙ c := by
    refine (hc _).trans (congrArg (fun t : ⦋d⦌ ⟶ ⦋d⦌ ↦ t.toOrderHom.monotone.functor ⋙ c) ?_)
    exact Equiv.apply_symm_apply _ _
  have ea : r.toOrderHom a = a := retraction_apply_of_mem ha
  have eb : r.toOrderHom b = b := retraction_apply_of_mem hb
  refine gridMaps_congr ((Functor.congr_obj hz a).trans (congrArg c.obj ea))
    ((Functor.congr_obj hz b).trans (congrArg c.obj eb)) ?_ hX hY hφ (z.2.2 a b hab L p)
  refine (Functor.hcongr_hom hz (homOfLE hab)).trans ?_
  have key : ∀ {a' b' : Fin (d + 1)} (_ : a' = a) (_ : b' = b) (f : a' ⟶ b'),
      c.map f ≍ c.map (homOfLE hab) := by
    rintro _ _ rfl rfl f
    exact heq_of_eq (congrArg c.map (Subsingleton.elim _ _))
  exact key ea eb _

end boundary

/-- A boundary in the grid part over a simplex of multi-simplices is filled there. -/
theorem exists_gridPart_filler {d : ℕ} (g : (∂Δ[d] : SSet.{0}) ⟶ (gridPart n : SSet.{0}))
    (c : ComposableArrows (MultiSimplex n)ᵒᵖ d)
    (hc : ∀ {m} (x : (∂Δ[d] : SSet.{0}).obj m), (g.app m x).1.2 =
      (SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone.functor ⋙ c) :
    ∃ z : (gridPart n : SSet.{0}) _⦋d⦌, z.1.2 = c ∧ ∀ (m : ℕ) (t : ⦋m⦌ ⟶ ⦋d⦌)
      (ht : SSet.stdSimplex.objEquiv.symm t ∈
        ((∂Δ[d] : (Δ[d] : SSet.{0}).Subcomplex)).obj (op ⦋m⦌)),
      ((gridPart n : SSet.{0}).map t.op z).1.1 = (g.app (op ⦋m⦌) ⟨_, ht⟩).1.1 := by
  let D := ForgetEnrichment SSet.{0} (LittleDiscs n)
  match d with
  | 0 =>
    obtain ⟨z, hz⟩ := exists_gridPart_zero c
    exact ⟨z, hz, fun m t ht ↦ absurd (fun a ↦ ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩) ht⟩
  | 1 =>
    obtain ⟨z, hz⟩ := exists_gridPart_one c
    refine ⟨z, hz, fun m t ht ↦ ?_⟩
    obtain ⟨j, hj⟩ : ∃ j, ∀ k, t.toOrderHom k ≠ j := by
      obtain ⟨j, hj⟩ := not_forall.1 ht
      exact ⟨j, fun k hk ↦ hj ⟨k, hk⟩⟩
    have hk : ∀ k, t.toOrderHom k = t.toOrderHom 0 := fun k ↦ by
      have := hj k
      have := hj 0
      generalize t.toOrderHom k = a, t.toOrderHom 0 = b at *
      fin_cases a <;> fin_cases b <;> fin_cases j <;> simp_all
    let s : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.const ⦋0⦌ ⦋1⦌ (t.toOrderHom 0)
    let e : ⦋m⦌ ⟶ ⦋0⦌ := SimplexCategory.const ⦋m⦌ ⦋0⦌ 0
    have ht' : e ≫ s = t := SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun k ↦ (hk k).symm))
    have hs : SSet.stdSimplex.objEquiv.symm s ∈
        ((∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex)).obj (op ⦋0⦌) := fun hsur ↦ by
      obtain ⟨_, hk'⟩ := hsur j
      exact hj 0 hk'
    have he : g.app (op ⦋m⦌) ⟨_, ht⟩ =
        (gridPart n : SSet.{0}).map e.op (g.app (op ⦋0⦌) ⟨_, hs⟩) := by
      refine Eq.trans ?_ (NatTrans.naturality_apply g e.op ⟨_, hs⟩)
      exact congrArg (g.app (op ⦋m⦌)) (Subtype.ext
        (congrArg SSet.stdSimplex.objEquiv.symm ht'.symm))
    rw [he, ← ht']
    show (SimplicialNerve D).map (e ≫ s).op z.1.1 =
      (SimplicialNerve D).map e.op (g.app (op ⦋0⦌) ⟨_, hs⟩).1.1
    refine Eq.trans (ConcreteCategory.congr_hom ((SimplicialNerve D).map_comp s.op e.op) z.1.1) ?_
    refine congrArg ((SimplicialNerve D).map e.op) ?_
    let y := g.app (op ⦋0⦌) ⟨_, hs⟩
    let x := (gridPart n : SSet.{0}).map s.op z
    have ho : ∀ a : Fin 1, vertexIndex x.1.1 a = vertexIndex y.1.1 a := fun a ↦ by
      rw [x.2.1 a, y.2.1 a]
      refine congrArg _ (Functor.congr_obj ?_ a)
      show ((CategoryTheory.nerve (MultiSimplex n)ᵒᵖ).map s.op z.1.2 : ComposableArrows _ 0) = _
      rw [hz]
      exact (hc ⟨_, hs⟩).symm
    refine ext_heq (fun a ↦ ho a.as.down) fun a b L p ↦ ?_
    obtain ⟨⟨a⟩⟩ := a
    obtain ⟨⟨b⟩⟩ := b
    obtain rfl := Subsingleton.elim (α := Fin 1) a b
    rw [show p = (CategoryTheory.Functor.const _).obj (𝟙 (pt.{0} a)) from chain_self_eq p]
    refine HEq.trans (heq_of_eq (congrArg (fun f ↦ f.app L PUnit.unit) (x.1.1.map_id (pt a)))) ?_
    exact (eId_heq (C := D) (ho a)).trans
      (heq_of_eq (congrArg (fun f ↦ f.app L PUnit.unit) (y.1.1.map_id (pt a)))).symm
  | k + 2 =>
    let σ₁ : (∂Δ[k + 2] : SSet.{0}) ⟶ SimplicialNerve D := g ≫ gridPartDiscs n
    have h₀ : (0 : Fin (k + 3)) < 1 := by simp
    have h₁ : (1 : Fin (k + 3)) < Fin.last (k + 2) := by simp [Fin.lt_def]
    have hv : ∀ a, (ForgetEnrichment.to SSet.{0}
        (vertexObj (hornPart σ₁ 1) h₀ h₁ a)).index = (SegalGamma.ofSimplices n).obj (c.obj a) := by
      intro a
      obtain ⟨j, -, hj⟩ := isSmall_singleton h₀ h₁ a
      rw [← boundaryFace_obj σ₁ h₀ h₁ (Finset.singleton_nonempty a) ⟨j, hj⟩
        (Finset.mem_singleton_self a)]
      refine (((g.app _ ⟨_, retraction_mem_boundary (Finset.singleton_nonempty a) ⟨j, hj⟩⟩).2.1
        a).trans ?_)
      refine congrArg _ ((Functor.congr_obj (hc ⟨_, retraction_mem_boundary
        (Finset.singleton_nonempty a) ⟨j, hj⟩⟩) a).trans ?_)
      refine congrArg c.obj ?_
      rw [Equiv.apply_symm_apply]
      exact retraction_apply_of_mem (Finset.mem_singleton_self a)
    let P : ∀ x y, (vertexObj (hornPart σ₁ 1) h₀ h₁ x ⟶[SSet.{0}]
        vertexObj (hornPart σ₁ 1) h₀ h₁ y).Subcomplex := fun x y ↦
      if h : x ≤ y then gridMaps (c.map (homOfLE h)) _ _ (hv x) (hv y) else ⊥
    have hPle : ∀ {x y} (h : x ≤ y), P x y = gridMaps (c.map (homOfLE h)) _ _ (hv x) (hv y) :=
      fun h ↦ dif_pos h
    have hle : ∀ {x y : Fin (k + 3)} {L} {f}, f ∈ (P x y).obj L → x ≤ y := fun {x y L f} hf ↦ by
      by_contra h
      rw [show P x y = ⊥ from dif_neg h] at hf
      exact hf
    obtain ⟨σ, hσ, hσe⟩ := exists_boundaryFiller σ₁ h₀ h₁ P
      (by rw [hPle (Fin.zero_le _)]; exact rlp_gridMaps _ _ _)
      (fun {x y z L f g'} hf hg ↦ by
        have hxy := hle hf
        have hyz := hle hg
        rw [hPle hxy] at hf
        rw [hPle hyz] at hg
        rw [hPle (hxy.trans hyz), show homOfLE (hxy.trans hyz) = homOfLE hxy ≫ homOfLE hyz from rfl,
          c.map_comp]
        exact comp_mem_gridMaps hf hg)
      (fun {x y L} j p hp ↦ by
        rw [hPle (le_of_chain p)]
        exact boundaryFace_mem g c hc _ _ (within_erase hp).left (within_erase hp).right _ p _ _
          (cast_heq _ _).symm)
    have hface : ∀ {S : Finset (Fin (k + 3))} (hS : S.Nonempty) (h : ∃ j, j ∉ S),
        (SimplicialNerve D).map (retraction S hS).op σ = boundaryFace σ₁ hS h := fun hS h ↦
      hσ _ _ (retraction_mem_boundary hS h)
    have hobj : ∀ a, σ.obj (pt a) = vertexObj (hornPart σ₁ 1) h₀ h₁ a := fun a ↦ by
      obtain ⟨j, -, hj⟩ := isSmall_singleton h₀ h₁ a
      rw [← boundaryFace_obj σ₁ h₀ h₁ (Finset.singleton_nonempty a) ⟨j, hj⟩
        (Finset.mem_singleton_self a), ← hface (Finset.singleton_nonempty a) ⟨j, hj⟩]
      exact congrArg (fun b ↦ σ.obj (pt b))
        (retraction_apply_of_mem (Finset.mem_singleton_self a)).symm
    have hv' : ∀ a, vertexIndex (n := n) (m := op ⦋k + 2⦌) σ a =
        (SegalGamma.ofSimplices n).obj (c.obj a) := fun a ↦
      (congrArg (fun o ↦ (ForgetEnrichment.to SSet.{0} o).index) (hobj a)).trans (hv a)
    refine ⟨⟨(σ, c), hv', fun a b hab L p ↦ ?_⟩, rfl, hσ⟩
    by_cases hex : a = 0 ∧ b = Fin.last _
    · obtain ⟨rfl, rfl⟩ := hex
      obtain ⟨φ, hφ, hσφ⟩ := hσe p
      rw [hPle (Fin.zero_le _)] at hφ
      exact gridMaps_congr rfl rfl HEq.rfl (hv' 0) (hv' (Fin.last _)) hσφ.symm hφ
    · obtain ⟨j, hj⟩ : ∃ j, Avoids j p := by
        by_cases ha : a = 0
        · exact ⟨Fin.last _, fun _ hk ↦ hex ⟨ha, Fin.last_le_iff.1 (le_of_mem p hk).2⟩⟩
        · exact ⟨0, fun _ hk ↦ ha (Fin.le_zero_iff.1 (le_of_mem p hk).1)⟩
      have hw := within_erase hj
      refine boundaryFace_mem g c hc ⟨a, hw.left⟩ ⟨j, Finset.notMem_erase _ _⟩ hw.left hw.right
        hab p _ _ ?_
      exact (app_heq_of_eq (hface ⟨a, hw.left⟩ ⟨j, Finset.notMem_erase _ _⟩).symm p).trans
        (app_retraction_heq σ _ hw)

/-- **The grid part lies over multi-simplices by a trivial fibration.** -/
theorem rlp_gridPartBase :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (gridPartBase n) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨d⟩
  refine ⟨fun {g v} sq ↦ ?_⟩
  let c : ComposableArrows (MultiSimplex n)ᵒᵖ d := SSet.yonedaEquiv v
  have hv : ∀ {m} (x : (Δ[d] : SSet.{0}).obj m), v.app m x =
      (SSet.stdSimplex.objEquiv x).toOrderHom.monotone.functor ⋙ c := fun {m} x ↦
    (congrArg (fun w : Δ[d] ⟶ CategoryTheory.nerve (MultiSimplex n)ᵒᵖ ↦ w.app m x)
      (SSet.yonedaEquiv.symm_apply_apply v)).symm.trans rfl
  have hw : (g ≫ gridPartBase n : (∂Δ[d] : SSet.{0}) ⟶ _) =
      (∂Δ[d] : (Δ[d] : SSet.{0}).Subcomplex).ι ≫ v := sq.w
  have hsq : ∀ {m} (x : (∂Δ[d] : SSet.{0}).obj m), (g.app m x).1.2 = v.app m x.1 := by
    intro m x
    have e := congrArg (fun k : (∂Δ[d] : SSet.{0}) ⟶ _ ↦ k.app m x) hw
    exact e
  obtain ⟨z, hz, hb⟩ := exists_gridPart_filler g c fun x ↦ (hsq x).trans (hv x.1)
  let l : (Δ[d] : SSet.{0}) ⟶ (gridPart n : SSet.{0}) := SSet.yonedaEquiv.symm z
  have hl₁ : ∀ (m : ℕ) (x : (∂Δ[d] : SSet.{0}).obj (op ⦋m⦌)),
      (l.app (op ⦋m⦌) x.1).1.1 = (g.app (op ⦋m⦌) x).1.1 := fun m x ↦ by
    obtain ⟨x, hx⟩ := x
    obtain ⟨t, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective x
    exact hb m t hx
  have hl₂ : ∀ {m} (x : (Δ[d] : SSet.{0}).obj m), (l.app m x).1.2 = v.app m x := fun {m} x ↦ by
    refine Eq.trans ?_ (hv x).symm
    show (CategoryTheory.nerve (MultiSimplex n)ᵒᵖ).map (SSet.stdSimplex.objEquiv x).op z.1.2 = _
    rw [hz]
    rfl
  have hleft : (∂Δ[d] : (Δ[d] : SSet.{0}).Subcomplex).ι ≫ l = g := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    obtain ⟨⟨k⟩⟩ := m
    have e₁ := hl₁ k x
    have e₂ := (hl₂ x.1).trans (hsq x).symm
    exact Subtype.ext (Prod.ext e₁ e₂)
  have hright : l ≫ gridPartBase n = v :=
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ hl₂ x
  exact ⟨⟨{ l := l, fac_left := hleft, fac_right := hright }⟩⟩

end Canon.LittleDiscs

namespace Canon.GridDiscs

open LittleDiscs

variable {n : ℕ}

/-- The family of a nesting of grids is a grid over its map of indices. -/
theorem isGrid_family {X Y : GridDiscs n} (f : X ⟶ Y) (l : ℕ) :
    RectilinearFamily.IsGrid ((toBase n).map f) (family f l) where
  map_eq := rfl
  radius_eq β β' s h h' := by
    obtain ⟨γ, hγ⟩ := Option.ne_none_iff_exists'.1 h
    obtain ⟨γ', hγ'⟩ := Option.ne_none_iff_exists'.1 h'
    change (SegalGamma.ofSimplicesHom f.1).toFun _ = _ at hγ hγ'
    simp only [family, hγ, hγ']
    rfl
  centre_eq β β' i s h h' e := by
    obtain ⟨γ, hγ⟩ := Option.ne_none_iff_exists'.1 h
    obtain ⟨γ', hγ'⟩ := Option.ne_none_iff_exists'.1 h'
    change (SegalGamma.ofSimplicesHom f.1).toFun _ = _ at hγ hγ'
    have eγ : finPiFinEquiv.symm γ i = finPiFinEquiv.symm γ' i :=
      ((SegalGamma.ofSimplicesHom_eq_some_iff f.1 β γ).1 hγ i).unique
        (e ▸ (SegalGamma.ofSimplicesHom_eq_some_iff f.1 β' γ').1 hγ' i)
    simp only [family, hγ, hγ', centre, Option.elim, ContinuousMap.const_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul]
    exact congrArg₂ (fun u v ↦ Y.radius⁻¹ * (u - v)) (congrArg (X.coord i) e)
      (congrArg (Y.coord i) eγ)
  spaced β β' γ γ' i s h h' e hlt := by
    change (SegalGamma.ofSimplicesHom f.1).toFun _ = _ at h h'
    have hn : n ≠ 0 := by rintro rfl; exact i.elim0
    simp only [family, h, h', hn, if_false, Option.elim, ContinuousMap.const_apply, centre,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    have := X.spaced i _ _ hlt
    rw [← div_eq_inv_mul, ← div_eq_inv_mul, ← mul_div_assoc, ← add_div,
      div_le_div_iff_of_pos_right Y.radius_pos]
    have hY : Y.coord i (finPiFinEquiv.symm γ i) = Y.coord i (finPiFinEquiv.symm γ' i) :=
      congrArg (Y.coord i) e
    have key : ∀ a b c d : ℝ, a + 2 * X.radius ≤ b → c = d → a - c + 2 * X.radius ≤ b - d :=
      fun _ _ _ _ _ _ ↦ by linarith
    exact key _ _ _ _ this hY

/-- Chains of nested grids in the grid part. -/
noncomputable def toGridPart (n : ℕ) : nerve (GridDiscs n) ⟶ (gridPart n : SSet.{0}) :=
  SSet.Subcomplex.lift (lift (toLittleDiscs n).ofNerve (nerveMap (toBase n))) (by
    rintro m _ ⟨c, rfl⟩
    exact ⟨fun _ ↦ rfl, fun a b hab L p ↦
      gridMaps_congr (hX := rfl) (hY := rfl) rfl rfl (heq_of_eq (congrArg (fun h ↦ (toBase n).map
        ((c : ComposableArrows _ m.unop.len).map h)) (Subsingleton.elim _ _))) rfl rfl HEq.rfl
        (isGrid_family _ L.unop.len)⟩)

/-- Chains of nested grids in the grid part go to their simplices of little discs. -/
theorem toGridPart_discs :
    toGridPart n ≫ gridPartDiscs n = (toLittleDiscs n).ofNerve :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-- Chains of nested grids in the grid part lie over their chains of multi-simplices. -/
theorem toGridPart_base : toGridPart n ≫ gridPartBase n = nerveMap (toBase n) :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-- The finite pointed sets under grids of discs are their sets of tuples of edges. -/
theorem ofNerve_toGamma_toBase :
    (toLittleDiscs n).ofNerve ≫ LittleDiscs.toGamma n =
      nerveMap (toBase n) ≫ nerveMap (SegalGamma.ofSimplices n) := by
  rw [← toGridPart_discs]
  exact comp_gridPart_toGamma _ toGridPart_base

end Canon.GridDiscs
