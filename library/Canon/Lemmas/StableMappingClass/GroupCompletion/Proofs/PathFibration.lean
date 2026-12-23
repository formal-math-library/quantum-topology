import Canon.Lemmas.StableMappingClass.GroupCompletion.Proofs.Simplices
import Canon.Lemmas.StableMappingClass.GroupCompletion.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# A path fibration built by filling horns

Filling all horns over the base, starting from a point and repeating countably often, gives a Kan
fibration with a weakly contractible total space. By induction on its cells, if a map has, over
each simplex, each vertex part trivial in homology in the whole, then its fibre includes in the
homotopy fibre by an inclusion trivial in homology.

## Main results

* `StableMappingClass.GroupCompletion.exists_fibration_of_point`: the fibration and its cell
  induction.
* `StableMappingClass.GroupCompletion.exists_fibration_homologyTrivial_fibre`: the group completion
  lemma.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory Limits HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open SSet (baseChange.complex)
open HigherCat CobordismProgram.Descent

namespace StableMappingClass.GroupCompletion

variable {B E : SSet.{u}}

section Step

variable {P : SSet.{u}} (π : P ⟶ B)

/-- A horn over the base with a filler in the base. -/
structure Problem where
  /-- The dimension less one. -/
  size : ℕ
  /-- The centre of the horn. -/
  centre : Fin (size + 2)
  /-- The horn. -/
  hornMap : (Λ[size + 1, centre] : SSet.{u}) ⟶ P
  /-- The simplex of the base. -/
  value : Δ[size + 1] ⟶ B
  /-- It fills the horn. -/
  comm : hornMap ≫ π = (Λ[size + 1, centre] : (Δ[size + 1] : SSet.{u}).Subcomplex).ι ≫ value

variable {π}

/-- The simplices after filling all horns. -/
abbrev StepObj (π : P ⟶ B) (l : SimplexCategoryᵒᵖ) : Type u :=
  P.obj l ⊕ Σ i : Problem π, {t : (Δ[i.size + 1] : SSet.{u}).obj l //
    t ∉ (Λ[i.size + 1, i.centre] : (Δ[i.size + 1] : SSet.{u}).Subcomplex).obj l}

/-- A simplex of an attached simplex. -/
noncomputable def inCell (i : Problem π) {l : SimplexCategoryᵒᵖ}
    (t : (Δ[i.size + 1] : SSet.{u}).obj l) : StepObj π l :=
  open Classical in
  if h : t ∈ (Λ[i.size + 1, i.centre] : (Δ[i.size + 1] : SSet.{u}).Subcomplex).obj l then
    .inl (i.hornMap.app l ⟨t, h⟩) else .inr ⟨i, t, h⟩

/-- A simplex of the horn keeps its value. -/
theorem inCell_of_mem (i : Problem π) {l : SimplexCategoryᵒᵖ}
    {t : (Δ[i.size + 1] : SSet.{u}).obj l}
    (h : t ∈ (Λ[i.size + 1, i.centre] : (Δ[i.size + 1] : SSet.{u}).Subcomplex).obj l) :
    inCell i t = .inl (i.hornMap.app l ⟨t, h⟩) := by
  classical
  rw [inCell, dif_pos h]

/-- A simplex off the horn is new. -/
theorem inCell_of_notMem (i : Problem π) {l : SimplexCategoryᵒᵖ}
    {t : (Δ[i.size + 1] : SSet.{u}).obj l}
    (h : t ∉ (Λ[i.size + 1, i.centre] : (Δ[i.size + 1] : SSet.{u}).Subcomplex).obj l) :
    inCell i t = .inr ⟨i, t, h⟩ := by
  classical
  rw [inCell, dif_neg h]

/-- The operators after filling all horns. -/
noncomputable def stepMap {l l' : SimplexCategoryᵒᵖ} (f : l ⟶ l') : StepObj π l → StepObj π l'
  | .inl z => .inl (P.map f z)
  | .inr ⟨i, t, _⟩ => inCell i ((Δ[i.size + 1] : SSet.{u}).map f t)

/-- The operators commute with the attached simplices. -/
theorem stepMap_inCell {l l' : SimplexCategoryᵒᵖ} (f : l ⟶ l') (i : Problem π)
    (t : (Δ[i.size + 1] : SSet.{u}).obj l) :
    stepMap f (inCell i t) = inCell i ((Δ[i.size + 1] : SSet.{u}).map f t) := by
  by_cases h : t ∈ (Λ[i.size + 1, i.centre] : (Δ[i.size + 1] : SSet.{u}).Subcomplex).obj l
  · rw [inCell_of_mem i h,
      inCell_of_mem i ((Λ[i.size + 1, i.centre] : (Δ[i.size + 1] : SSet.{u}).Subcomplex).map f h)]
    exact congrArg Sum.inl (NatTrans.naturality_apply i.hornMap f ⟨t, h⟩).symm
  · rw [inCell_of_notMem i h]
    rfl

variable (π) in
/-- The simplicial set with all horns filled. -/
noncomputable def step : SSet.{u} where
  obj := StepObj π
  map f := ↾(stepMap f)
  map_id l := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    rcases z with z | ⟨i, t, h⟩
    · exact congrArg Sum.inl (Functor.map_id_apply P l z)
    · change inCell i ((Δ[i.size + 1] : SSet.{u}).map (𝟙 l) t) = Sum.inr ⟨i, t, h⟩
      rw [Functor.map_id_apply, inCell_of_notMem i h]
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    rcases z with z | ⟨i, t, h⟩
    · exact congrArg Sum.inl (Functor.map_comp_apply P f g z)
    · change inCell i ((Δ[i.size + 1] : SSet.{u}).map (f ≫ g) t) =
        stepMap g (inCell i ((Δ[i.size + 1] : SSet.{u}).map f t))
      rw [stepMap_inCell, Functor.map_comp_apply]

variable (π) in
/-- The inclusion of the given simplicial set. -/
noncomputable def stepIncl : P ⟶ step π where
  app _ := ↾Sum.inl
  naturality _ _ _ := rfl

/-- The attached simplices. -/
noncomputable def stepCell (i : Problem π) : (Δ[i.size + 1] : SSet.{u}) ⟶ step π where
  app _ := ↾(inCell i)
  naturality l l' f := by
    ext t
    exact (stepMap_inCell f i t).symm

variable (π) in
/-- The map to the base after filling. -/
noncomputable def stepProj : step π ⟶ B where
  app l := ↾fun z => z.elim (fun z => π.app l z) fun w => w.1.value.app l w.2.1
  naturality l l' f := by
    ext z
    rcases z with z | ⟨i, t, h⟩
    · exact NatTrans.naturality_apply π f z
    · refine Eq.trans ?_ (NatTrans.naturality_apply i.value f t)
      change (inCell i ((Δ[i.size + 1] : SSet.{u}).map f t)).elim (fun z => π.app l' z)
        (fun w => w.1.value.app l' w.2.1) = _
      by_cases h' : (Δ[i.size + 1] : SSet.{u}).map f t ∈
          (Λ[i.size + 1, i.centre] : (Δ[i.size + 1] : SSet.{u}).Subcomplex).obj l'
      · rw [inCell_of_mem i h', Sum.elim_inl]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app i.comm l') ⟨_, h'⟩
      · rw [inCell_of_notMem i h', Sum.elim_inr]

end Step

/-- A stage with its map to the base. -/
structure Stage (B : SSet.{u}) where
  /-- The simplicial set. -/
  left : SSet.{u}
  /-- The map to the base. -/
  hom : left ⟶ B

variable (b : Δ[0] ⟶ B)

/-- The stages. -/
noncomputable def stageAt : ℕ → Stage B
  | 0 => ⟨Δ[0], b⟩
  | m + 1 => ⟨step (stageAt m).hom, stepProj (stageAt m).hom⟩

/-- The sequence of stages. -/
noncomputable def stageSeq : ℕ ⥤ SSet.{u} :=
  Functor.ofSequence (X := fun m => (stageAt b m).left) fun m => stepIncl (stageAt b m).hom

/-- The cocone of the stages over the base. -/
noncomputable def stageCocone : Cocone (stageSeq b) where
  pt := B
  ι := NatTrans.ofSequence (G := (Functor.const ℕ).obj B) (fun m => (stageAt b m).hom) fun m =>
    (congrArg (· ≫ (stageAt b (m + 1)).hom)
      (Functor.ofSequence_map_homOfLE_succ _ m)).trans (Category.comp_id _).symm

/-- The inclusions of the stages are injective. -/
theorem stageSeq_map_injective {i j : ℕ} (h : i ≤ j) (l) :
    Function.Injective (((stageSeq b).map (homOfLE h)).app l) := by
  induction h with
  | refl => intro z z' e; simpa [homOfLE_refl, Functor.map_id] using e
  | @step j h ih =>
    intro z z' e
    have hs : (stageSeq b).map (homOfLE (Nat.le_succ_of_le h)) =
        (stageSeq b).map (homOfLE h) ≫ stepIncl (stageAt b j).hom := by
      rw [show homOfLE (Nat.le_succ_of_le h) = homOfLE h ≫ homOfLE (Nat.le_add_right j 1) from rfl,
        Functor.map_comp]
      exact congrArg _ (Functor.ofSequence_map_homOfLE_succ _ j)
    rw [hs] at e
    exact ih (Sum.inl_injective e)

/-- **A path fibration with cell induction.** Over every vertex there are a Kan fibration and a
point over the vertex such that a class closed under attaching, containing the vertex parts over
all simplices of a map, contains the part over the point in the whole base change. -/
theorem exists_fibration_of_point :
    ∃ (Q : SSet.{u}) (t : Q ⟶ B) (q₀ : Δ[0] ⟶ Q), Fibration t ∧ q₀ ≫ t = b ∧
      ∀ (R : ∀ {K : SSet.{u}}, K.Subcomplex → K.Subcomplex → Prop) (_ : AttachingStable R)
        (E : SSet.{u}) (p : E ⟶ B) (_ : VertexTrivial R p),
        R (over p t (SSet.Subcomplex.range q₀)) ⊤ := by
  classical
  let F := stageSeq b
  let π : colimit F ⟶ B := colimit.desc F (stageCocone b)
  let incl : ∀ m, (stageAt b m).left ⟶ colimit F := fun m => colimit.ι F m
  have hincl : ∀ m l z, π.app l ((incl m).app l z) = (stageAt b m).hom.app l z := fun m l z =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (colimit.ι_desc (stageCocone b) m) l) z
  have hinl : ∀ m l z,
      (incl (m + 1)).app l (Sum.inl z : StepObj (stageAt b m).hom l) = (incl m).app l z :=
    fun m l z => by
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
        (colimit.w F (homOfLE (Nat.le_add_right m 1))) l) z)
      refine congrArg ((incl (m + 1)).app l) ?_
      have e : F.map (homOfLE (Nat.le_add_right m 1)) = stepIncl (stageAt b m).hom :=
        Functor.ofSequence_map_homOfLE_succ _ m
      rw [e]
      rfl
  have hev : ∀ l, IsColimit (((evaluation _ _).obj l).mapCocone (colimit.cocone F)) := fun l =>
    isColimitOfPreserves ((evaluation _ _).obj l) (colimit.isColimit F)
  have hex : ∀ l (z : (colimit F).obj l), ∃ m z₀, (incl m).app l z₀ = z := fun l z =>
    Types.jointly_surjective_of_isColimit (hev l) z
  have hinj : ∀ m l, Function.Injective ((incl m).app l) := fun m l z z' e => by
    obtain ⟨k, f, g, hk⟩ := (Types.FilteredColimit.isColimit_eq_iff _ (hev l)).1 e
    rw [Subsingleton.elim g f, Subsingleton.elim f (homOfLE (leOfHom f))] at hk
    exact stageSeq_map_injective b (leOfHom f) l hk
  let S : ℕ → (colimit F).Subcomplex := fun m => SSet.Subcomplex.range (incl m)
  have hmono : ∀ m, S m ≤ S (m + 1) := by
    rintro m l _ ⟨z, rfl⟩
    exact ⟨_, hinl m l z⟩
  refine ⟨colimit F, π, incl 0, ?_, ?_, ?_⟩
  · rw [SSet.modelCategoryQuillen.fibration_iff]
    intro _ _ g hg
    simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hg
    obtain ⟨n, ⟨j⟩⟩ := hg
    refine ⟨fun {h β} sq => ?_⟩
    -- the horn lies in one stage
    choose lev zlev hlev using hex
    let M : ℕ := Finset.univ.sup fun i : Fin (n + 2) =>
      if hi : i ≠ j then lev _ (h.app (op ⦋n⦌) (SSet.horn.face j i hi)) else 0
    have hle : ∀ {i k}, i ≤ k → ∀ l, (S i).obj l ⊆ (S k).obj l := fun {i k} hik l =>
      monotone_nat_of_le_succ hmono hik l
    have hin : SSet.Subcomplex.range h ≤ S M := by
      rintro ⟨⟨a⟩⟩ _ ⟨t, rfl⟩
      obtain ⟨i, hi⟩ := (SSet.mem_horn_iff_notMem_range t.1 j).1 t.2
      obtain ⟨hij, hmiss⟩ : i ≠ j ∧ ∀ y, t.1 y ≠ i := ⟨hi.1, fun y hy => hi.2 ⟨y, hy⟩⟩
      let e := finSuccAboveOrderIso i
      let κ : ⦋a⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk ⟨fun y => e.symm ⟨t.1 y, hmiss y⟩,
        fun y y' hy => e.symm.monotone (SSet.stdSimplex.monotone_apply t.1 hy)⟩
      have ht : t = (Λ[n + 1, j] : SSet.{u}).map κ.op (SSet.horn.face j i hij) :=
        Subtype.ext (SSet.stdSimplex.ext _ _ fun y =>
          (congrArg Subtype.val (e.apply_symm_apply ⟨t.1 y, hmiss y⟩)).symm)
      rw [ht, NatTrans.naturality_apply]
      refine (S M).map κ.op (hle ?_ _ ⟨_, hlev _ _⟩)
      refine le_trans ?_ (Finset.le_sup (Finset.mem_univ i))
      rw [dif_pos hij]
    have : Mono (incl M) :=
      have : ∀ l, Mono ((incl M).app l) := fun l => (mono_iff_injective _).2 (hinj M l)
      NatTrans.mono_of_mono_app _
    let h' : (Λ[n + 1, j] : SSet.{u}) ⟶ (stageAt b M).left :=
      SSet.Subcomplex.lift h hin ≫ inv (SSet.Subcomplex.toRange (incl M))
    have hh' : h' ≫ incl M = h := by
      have e : inv (SSet.Subcomplex.toRange (incl M)) ≫ incl M = (S M).ι :=
        (IsIso.inv_comp_eq _).2 (SSet.Subcomplex.toRange_ι _).symm
      simp only [h', Category.assoc, e]
      rfl
    let pr : Problem (stageAt b M).hom := ⟨n, j, h', β, by
      have e : incl M ≫ π = (stageAt b M).hom := colimit.ι_desc (stageCocone b) M
      rw [← sq.w, ← e, ← Category.assoc, hh']⟩
    refine CommSq.HasLift.mk'
      { l := stepCell pr ≫ incl (M + 1)
        fac_left := ?_
        fac_right := ?_ }
    · ext l t
      refine ((congrArg ((incl (M + 1)).app l) (inCell_of_mem pr t.2)).trans
        (hinl M _ _)).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hh' l) t
    · ext l t
      refine (hincl (M + 1) _ _).trans ?_
      change (inCell pr t).elim _ _ = _
      by_cases ht : t ∈ (Λ[n + 1, j] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj l
      · refine (congrArg (Sum.elim _ _) (inCell_of_mem pr ht)).trans ?_
        exact ConcreteCategory.congr_hom (NatTrans.congr_app pr.comm l) ⟨t, ht⟩
      · exact congrArg (Sum.elim _ _) (inCell_of_notMem pr ht)
  · exact colimit.ι_desc (stageCocone b) 0
  · intro R hR E p h
    refine hR.chain (fun m => over p π (S m)) (fun m l z hz => hmono m _ hz)
      (fun l z => (hex l z.1.2).imp fun m ⟨z₀, hz₀⟩ => ⟨z₀, hz₀⟩) fun m => ?_
    let cell : ∀ i : Problem (stageAt b m).hom, (Δ[i.size + 1] : SSet.{u}) ⟶ colimit F :=
      fun i => stepCell i ≫ incl (m + 1)
    have hcell : ∀ (i : Problem (stageAt b m).hom), cell i ≫ π = i.value := fun i => by
      ext l t
      refine (hincl (m + 1) _ _).trans ?_
      change (inCell i t).elim _ _ = _
      by_cases ht : t ∈ (Λ[i.size + 1, i.centre] : (Δ[i.size + 1] : SSet.{u}).Subcomplex).obj l
      · refine (congrArg (Sum.elim _ _) (inCell_of_mem i ht)).trans ?_
        exact ConcreteCategory.congr_hom (NatTrans.congr_app i.comm l) ⟨t, ht⟩
      · exact congrArg (Sum.elim _ _) (inCell_of_notMem i ht)
    have hmem : ∀ i l t, (cell i).app l t ∈ (S m).obj l ↔
        t ∈ (Λ[i.size + 1, i.centre] : (Δ[i.size + 1] : SSet.{u}).Subcomplex).obj l := by
      intro i l t
      refine ⟨fun ⟨z, hz⟩ => ?_, fun ht => ⟨i.hornMap.app l ⟨t, ht⟩, (hinl m l _).symm.trans
        (congrArg ((incl (m + 1)).app l) (inCell_of_mem i ht).symm)⟩⟩
      by_contra ht
      have e := hinj (m + 1) l ((hinl m l z).trans hz)
      exact Sum.inl_ne_inr (e.trans (inCell_of_notMem i ht))
    refine hR.attach (Q := fun i => (baseChange.complex i.value p : SSet.{u}))
      (fun l z hz => hmono m _ hz) (fun i => reindex (cell i) (hcell i) p)
      (fun i l z => ⟨_, rfl⟩) ?_ ?_ fun i => ?_
    · rintro l z ⟨w | ⟨i, t, ht⟩, hw⟩
      · exact Or.inl ⟨w, (hinl m l w).symm.trans hw⟩
      · have e : (cell i).app l t = z.1.2 :=
          (congrArg ((incl (m + 1)).app l) (inCell_of_notMem i ht)).trans hw
        refine Or.inr ⟨i, ⟨(z.1.1, t), ?_⟩, Subtype.ext (Prod.ext rfl e)⟩
        refine z.2.trans ?_
        rw [← e]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (hcell i) l) t
    · intro l i z i' z' hz he
      have ht : z.1.2 ∉ (Λ[i.size + 1, i.centre] : (Δ[i.size + 1] : SSet.{u}).Subcomplex).obj l :=
        fun h' => hz ((hmem i l _).2 h')
      have e₁ : z.1.1 = z'.1.1 := congrArg (fun w => w.1.1) he
      have e₂ : inCell i z.1.2 = inCell i' z'.1.2 :=
        hinj (m + 1) l (congrArg (fun w => w.1.2) he)
      obtain ⟨⟨e₀, t⟩, hw⟩ := z
      obtain ⟨⟨e₀', t'⟩, hw'⟩ := z'
      change e₀ = e₀' at e₁
      subst e₁
      rw [inCell_of_notMem i ht] at e₂
      by_cases ht' : t' ∈
          (Λ[i'.size + 1, i'.centre] : (Δ[i'.size + 1] : SSet.{u}).Subcomplex).obj l
      · rw [inCell_of_mem i' ht'] at e₂
        cases e₂
      · rw [inCell_of_notMem i' ht'] at e₂
        cases e₂
        rfl
    · convert VertexTrivial.horn hR h i.value i.centre using 1
      ext l z
      exact hmem i l z.1.2

/-- Over the identity, the part over a vertex of a simplex is a point in a simplex. -/
theorem vertexTrivial_id : VertexTrivial
    (fun {K : SSet.{u}} (A C : K.Subcomplex) => IsWeaklyTrivial A C) (𝟙 B) := by
  intro n σ v
  rw [isWeaklyTrivial_top_iff]
  let pt : (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm v)
  have hpt : IsWeakEquivalence pt :=
    isWeakEquivalence_of_homotopyInverse pt _ (vertex_homotopyInverse pt).1
      (vertex_homotopyInverse pt).2
  let A := over (𝟙 B) σ (SSet.stdSimplex.face {v})
  let c : (baseChange.complex σ (𝟙 B) : SSet.{u}) ⟶ Δ[n] := toBase σ (𝟙 B)
  have hc : IsWeakEquivalence c := isWeakEquivalence_of_bijective _ fun l =>
    ⟨fun z z' e => Subtype.ext (Prod.ext
      (z.2.trans (Eq.trans (congrArg (σ.app _) e) z'.2.symm) :) e),
    fun t => ⟨⟨(σ.app _ t, t), rfl⟩, rfl⟩⟩
  let a : (A : SSet.{u}) ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from _
  have ha : IsWeakEquivalence a := by
    refine isWeakEquivalence_of_bijective _ fun l => ?_
    obtain ⟨⟨m⟩, rfl⟩ : ∃ j : SimplexCategory, l = op j := ⟨l.unop, rfl⟩
    let q : (Δ[n] : SSet.{u}) _⦋m⦌ := SSet.stdSimplex.objMk (OrderHom.const _ v)
    refine ⟨fun ⟨z, hz⟩ ⟨z', hz'⟩ _ => Subtype.ext ?_, fun s => ⟨⟨⟨(σ.app _ q, q), rfl⟩,
      (SSet.stdSimplex.mem_face_iff _ _).2 fun _ => Finset.mem_singleton.2 rfl⟩,
      SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)⟩⟩
    have e : z.1.2 = z'.1.2 := SSet.stdSimplex.ext _ _ fun i =>
      (Finset.mem_singleton.1 ((SSet.stdSimplex.mem_face_iff _ _).1 hz i)).trans
        (Finset.mem_singleton.1 ((SSet.stdSimplex.mem_face_iff _ _).1 hz' i)).symm
    exact Subtype.ext (Prod.ext
      (z.2.trans (Eq.trans (congrArg (σ.app _) e) z'.2.symm) :) e)
  refine hc.of_comp_right ?_
  rw [show A.ι ≫ c = a ≫ pt from ?_]
  · exact ha.comp hpt
  · ext ⟨⟨m⟩⟩ ⟨z, hz⟩ i
    exact congrArg Fin.val (Finset.mem_singleton.1 ((SSet.stdSimplex.mem_face_iff _ _).1 hz i) :)

/-- **The group completion lemma.** If over every simplex of the base each vertex part of a map is
trivial in homology in the whole, then for every vertex there is a Kan fibration from a weakly
contractible pointed simplicial set to the base such that the fibre is trivial in homology in the
base change. -/
theorem exists_fibration_homologyTrivial_fibre (k : Type u) [CommRing k] (p : E ⟶ B)
    (h : VertexTrivial (fun {K : SSet.{u}} (A C : K.Subcomplex) => IsHomologyTrivial k A C) p)
    (b : Δ[0] ⟶ B) :
    ∃ (Q : SSet.{u}) (t : Q ⟶ B) (q₀ : Δ[0] ⟶ Q), Fibration t ∧ q₀ ≫ t = b ∧
      IsWeakEquivalence q₀ ∧
      IsHomologyTrivial k (over p t (SSet.Subcomplex.range q₀)) ⊤ := by
  obtain ⟨Q, t, q₀, ht, hq, hcells⟩ := exists_fibration_of_point b
  refine ⟨Q, t, q₀, ht, hq, ?_, hcells _ (attachingStable_homology k) E p h⟩
  have hw := (isWeaklyTrivial_top_iff _).1
    (hcells _ attachingStable_weakEquivalence B (𝟙 B) vertexTrivial_id)
  let c : (baseChange.complex t (𝟙 B) : SSet.{u}) ⟶ Q := toBase t (𝟙 B)
  have hc : IsWeakEquivalence c := isWeakEquivalence_of_bijective _ fun l =>
    ⟨fun z z' e => Subtype.ext (Prod.ext
      (z.2.trans (Eq.trans (congrArg (t.app _) e) z'.2.symm) :) e),
    fun x => ⟨⟨(t.app _ x, x), rfl⟩, rfl⟩⟩
  let A := over (𝟙 B) t (SSet.Subcomplex.range q₀)
  let a : (A : SSet.{u}) ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from _
  have ha : IsWeakEquivalence a := isWeakEquivalence_of_bijective _ fun l =>
    ⟨fun ⟨z, ⟨s, hs⟩⟩ ⟨z', ⟨s', hs'⟩⟩ _ => Subtype.ext (by
      obtain rfl : s = s' :=
        SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
      have e : z.1.2 = z'.1.2 := hs.symm.trans hs'
      exact Subtype.ext (Prod.ext
        (z.2.trans (Eq.trans (congrArg (t.app _) e) z'.2.symm) :) e)),
    fun s => ⟨⟨⟨(t.app _ (q₀.app _ s), q₀.app _ s), rfl⟩, ⟨s, rfl⟩⟩,
      SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)⟩⟩
  refine ha.of_comp_left ?_
  rw [show a ≫ q₀ = A.ι ≫ c from ?_]
  · exact hw.comp hc
  · ext l ⟨z, ⟨s, hs⟩⟩
    refine Eq.trans ?_ hs
    exact congrArg (q₀.app l)
      (SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))

end StableMappingClass.GroupCompletion
