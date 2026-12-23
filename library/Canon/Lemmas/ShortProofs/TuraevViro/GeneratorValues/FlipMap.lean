/-
The map of a flip of a diagonal on the state spaces.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.FlipErase
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.FlipSum
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.FlipTree

/-!
# The map of a flip

Two triangulated surfaces that differ by a flip have one decomposition in common: the
quadrilateral with neither diagonal.  The map of the tetrahedron between them, followed by the
erasure of the new diagonal, is the erasure of the old one followed by reading the quadrilateral
from its next side.

## Main results

* `eraseCut_comp_partialMap`: the map of a flip.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StateSum StringNet
open PreAbstractSimplicialComplex
open TuraevViro (DiscClosure RelativeComplex discTransport)
open TuraevViro.Excision (rebaseState rebaseState_tprod discWordTurn discWordTurn_of_eq insertAt
  IsPushout IsReplacement)
open TuraevViro.RelativeComplex (LabelledState mapEdge mapTriangle exists_mapEdge_eq
  exists_mapTriangle_eq)
open ShortProofs.TuraevViroRelative (StateIndex stateIndex)

section Turn

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}

/-- Reading from the same side. -/
theorem discWordTurn_of_base_eq (A : D → C) {d d' : D} (hd : d = d') (h : M.face d = M.face d')
    (y : Option (Center C)) (hy : y ≠ none → d = d')
    (ψ : 𝟙_ C ⟶ discWord y (listObj A (walk M d))) :
    discWordTurn A h y hy ψ = ψ ≫ eqToHom (by rw [hd]) := by
  subst hd
  rw [discWordTurn_of_eq, eqToHom_refl, Category.comp_id]

/-- Reading an ordinary 2-cell from another side. -/
theorem discWordTurn_of_none (A : D → C) {d d' : D} (h : M.face d = M.face d')
    {y : Option (Center C)} (hy₀ : y = none) (hy : y ≠ none → d = d')
    (ψ : 𝟙_ C ⟶ listObj A (walk M d)) (e e') :
    discWordTurn A h y hy (ψ ≫ eqToHom e) = turnWalk M A h ψ ≫ eqToHom e' := by
  subst hy₀
  exact (congrArg (turnWalk M A h) (Category.comp_id ψ)).trans (Category.comp_id _).symm

omit [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- The sides of a 2-cell with four sides, one after the other. -/
theorem walk_four {a₀ a₁ a₂ a₃ x : D} (h : walk M x = [a₀, a₁, a₂, a₃]) :
    a₀ = x ∧ (M.rot⁻¹ * M.flip) x = a₁ := by
  have hl : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) x = 4 := by
    have := congrArg List.length h
    simpa [walk] using this
  rw [walk, hl] at h
  simp only [List.iterate, List.cons.injEq] at h
  exact ⟨h.1.symm, h.2.1⟩

omit [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- The step after the first side of a kept 2-cell with three sides. -/
theorem map_next_of_map_walk {D' : Type t} (ι : D → D') {x : D} {b₀ b₁ b₂ : D'}
    (h : (walk M x).map ι = [b₀, b₁, b₂]) : ι ((M.rot⁻¹ * M.flip) x) = b₁ := by
  have hl : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) x = 3 := by
    have := congrArg List.length h
    simpa [walk] using this
  rw [walk, hl] at h
  simp only [List.iterate, List.map_cons, List.cons.injEq] at h
  exact h.2.1

end Turn

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

section Lift

variable {n mM : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
  {KS LW : PreAbstractSimplicialComplex (Fin 4)} {M : PreAbstractSimplicialComplex (Fin mM)}
  {i : Fin 4 → Fin n} {j : Fin 4 → Fin 4} {f : Fin n → Fin mM} {g : Fin 4 → Fin mM}
  {π : Equiv.Perm (Fin 4)} {χ : Fin 4 → Fin 4 → SimpleClass C}
  {s : Fin 4 → Fin 4 → Fin 4 → StateIndex k C}

/-- **What the replaced part reads, the surface reads.** -/
theorem Reads.lift (hp : IsPushout KS K LW M i j f g)
    (hL : (Finset.univ : Finset (Fin 4)) ∈ LW.faces)
    {z : LabelledState k C K}
    (hz : Reads k π (z.restrict i hp.strictMono_left hp.image_left_mem k) χ s) :
    (∀ (e : K.OrdEdge) (a b : Fin 4), e.1 = (i (π a), i (π b)) → z.1 e = χ a b) ∧
      ∀ (t : K.OrdTriangle) (a b c : Fin 4), t.1 = (i (π a), i (π b), i (π c)) →
        s a b c = stateIndex k z.1 t (z.2 t) := by
  classical
  have himg : ∀ s : Finset (Fin 4), (s.image i).image f = (s.image j).image g := fun s => by
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun x _ => hp.comp_eq x
  refine ⟨fun e a b he => ?_, fun t a b c ht => ?_⟩
  · obtain ⟨s', hs', hsi⟩ := hp.common {e.1.1, e.1.2} e.2.2 (({π a, π b} : Finset _).image j)
      (mem_faces_of_subset hL (Finset.subset_univ _)
        ((Finset.insert_nonempty _ _).image j))
      (by rw [← himg]; simp [he, Finset.image_insert])
    obtain ⟨e₀, rfl⟩ := exists_mapEdge_eq i hp.strictMono_left hp.image_left_mem e hs' hsi
    exact hz.1 e₀ a b (Prod.ext (hp.strictMono_left.injective (congrArg Prod.fst he))
      (hp.strictMono_left.injective (congrArg Prod.snd he)))
  · obtain ⟨s', hs', hsi⟩ := hp.common {t.1.1, t.1.2.1, t.1.2.2} t.2.2.2
      (({π a, π b, π c} : Finset _).image j)
      (mem_faces_of_subset hL (Finset.subset_univ _)
        ((Finset.insert_nonempty _ _).image j))
      (by rw [← himg]; simp [ht, Finset.image_insert])
    obtain ⟨t₀, rfl⟩ := exists_mapTriangle_eq i hp.strictMono_left hp.image_left_mem t hs' hsi
    exact hz.2 t₀ a b c (Prod.ext (hp.strictMono_left.injective (congrArg Prod.fst ht))
      (Prod.ext (hp.strictMono_left.injective (congrArg (fun x => x.2.1) ht))
        (hp.strictMono_left.injective (congrArg (fun x => x.2.2) ht))))

end Lift

variable {n₁ n₂ mM : ℕ} {ι ι' : Type}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι → Fin n₂}
  {KS KS' : PreAbstractSimplicialComplex (Fin 4)} {PS PS' : Set (Fin 3 → Fin 4)}
  {vS vS' : ι' → Fin 4} {T : DiscClosure K₁ P₁ v₁} {T' : DiscClosure K₂ P₂ v₂}
  {S : DiscClosure KS PS vS} {S' : DiscClosure KS' PS' vS'}
  {LW : PreAbstractSimplicialComplex (Fin 4)} {QW : Set (Fin 4 → Fin 4)}
  {M : PreAbstractSimplicialComplex (Fin mM)} {W : RelativeComplex S S' LW QW}
  {e : Fin 4 → Fin n₁} {e' : Fin 4 → Fin n₂} {q : Fin n₁ → Fin mM} {q' : Fin n₂ → Fin mM}
  {g : Fin 4 → Fin mM} {π : Equiv.Perm (Fin 4)}
  {D₀ V₀ E₀ F₀ : Type} [Finite D₀] {M₀ : CombinatorialMapB D₀ V₀ E₀ F₀}
  {o₀ : StringNet.Orientation M₀} {ι₁ : D₀ → K₁.Dart} {ι₂ : D₀ → K₂.Dart}
  {dT : K₁.Dart} {dT' : K₂.Dart}
  {b₁ : {b : K₁.OrdTriangle ⊕ ι → K₁.Dart // ∀ f, T.toMap.face (b f) = f}}
  {b₂ : {b : K₂.OrdTriangle ⊕ ι → K₂.Dart // ∀ f, T'.toMap.face (b f) = f}}
  {b₀ b₀' : {b : F₀ → D₀ // ∀ f, M₀.face (b f) = f}}

open Classical in
/-- **The map of a flip**: followed by the erasure of the new diagonal `0 2` it is the erasure of
the old diagonal `1 3`, the quadrilateral read from its next side. -/
theorem eraseCut_comp_partialMap (h : IsReplacement W T T' M e e' q q' g)
    (hK : IsFirstCut π KS) (hK' : IsSecondCut π KS')
    (hL : (Finset.univ : Finset (Fin 4)) ∈ LW.faces)
    (hQ : (id : Fin 4 → Fin 4) ∈ QW ↔ Equiv.Perm.sign π = 1)
    (hdT : dT.1 = (e (π 1), e (π 3)))
    (hdTu : ((T.rot⁻¹ * Dart.flip K₁) dT).1 = (e (π 3), e (π 2)))
    (hdTw : ((T.rot⁻¹ * Dart.flip K₁) (T.toMap.flip dT)).1 = (e (π 1), e (π 0)))
    (hdT' : dT'.1 = (e' (π 0), e' (π 2)))
    (hdTu' : ((T'.rot⁻¹ * Dart.flip K₂) dT').1 = (e' (π 2), e' (π 1)))
    (hdTw' : ((T'.rot⁻¹ * Dart.flip K₂) (T'.toMap.flip dT')).1 = (e' (π 0), e' (π 3)))
    (hι : ∀ x, q (ι₁ x).1.1 = q' (ι₂ x).1.1 ∧ q (ι₁ x).1.2 = q' (ι₂ x).1.2)
    (hc₁ : EraseCompatible T.toMap M₀ ι₁ dT T.orientation o₀ b₁.1 b₀.1)
    (hc₂ : EraseCompatible T'.toMap M₀ ι₂ dT' T'.orientation o₀ b₂.1 b₀'.1)
    (hb₁ : ∀ j : ι, T.base.1 (Sum.inr j) = b₁.1 (Sum.inr j))
    (hb₂ : ∀ j : ι, T'.base.1 (Sum.inr j) = b₂.1 (Sum.inr j))
    (hb₀ : ∀ f, f ≠ hc₁.1.faceMap (T.toMap.face dT) → b₀.1 f = b₀'.1 f)
    (Y : ι → Center C) (Y₀ : F₀ → Option (Center C))
    (hY₁ : ∀ f, T.colours Y f = Y₀ (hc₁.1.faceMap f))
    (hnone₁ : Y₀ (hc₁.1.faceMap (T.toMap.face dT)) = none)
    (hY₂ : ∀ f, T'.colours Y f = Y₀ (hc₂.1.faceMap f))
    (hnone₂ : Y₀ (hc₂.1.faceMap (T'.toMap.face dT')) = none)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) :
    (eraseCut k T' Y hc₂ hb₂ hY₂ hnone₂ ⟨r.1, r.2.1⟩).toLinearMap ∘ₗ h.partialMap k Y r D =
      (rebaseState k (base := b₀) (base' := b₀') o₀ Y₀
          (fun f hf => hb₀ f fun hn => hf (hn ▸ hnone₁)) ⟨r.1, r.2.1⟩).toLinearMap ∘ₗ
        (eraseCut k T Y hc₁ hb₁ hY₁ hnone₁ ⟨r.1, r.2.1⟩).toLinearMap := by
  have hid : ∀ {w : Fin 4 → Fin 4}, StrictMono w → w = id := fun hw =>
    funext fun i => le_antisymm (hw.le_id i) (hw.id_le i)
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have : Finite LW.OrdEdge := Subtype.finite
  have : Finite LW.OrdTriangle := Subtype.finite
  let _ : Fintype (LabelledState k C LW) := Fintype.ofFinite _
  have hq := h.source_pushout.strictMono_inl
  have hq' := h.target_pushout.strictMono_inl
  have hcorner : ∀ a, q (e a) = q' (e' a) := fun a => by
    rw [h.source_pushout.comp_eq, h.target_pushout.comp_eq, hid W.source_strictMono,
      hid W.target_strictMono]
  have hedge : ∀ {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)} (d : K.Dart),
      (Dart.edge d).1 = d.1 ∨ (Dart.edge d).1 = (d.1.2, d.1.1) := fun d => by
    rcases lt_or_gt_of_ne d.2.1 with hlt | hlt
    · exact Or.inl (congrArg Subtype.val (dif_pos hlt))
    · exact Or.inr (congrArg Subtype.val (dif_neg hlt.not_gt))
  have hne₂₃ : e (π 2) ≠ e (π 3) := fun hh => π.injective.ne (show (2 : Fin 4) ≠ 3 by decide)
    (h.source_pushout.strictMono_left.injective hh)
  have hhead : ∀ {D V E F : Type} [Finite D] (N : CombinatorialMapB D V E F) (d : D),
      (walk N d).head? = some d := fun N d => by
    rw [show walk N d = d :: (walk N d).tail from CombinatorialMapB.iterate_eq_cons_tail _ _
      (Function.minimalPeriod_pos_of_mem_periodicPts
        ((N.rot⁻¹ * N.flip).injective.mem_periodicPts d))]
    rfl
  -- the two triangles at each diagonal
  have hinl : ∀ {g : K₁.OrdTriangle ⊕ ι}, T.colours Y g = none → ∃ t, g = Sum.inl t := by
    rintro (t | j) hg
    exacts [⟨t, rfl⟩, absurd hg (Option.some_ne_none _)]
  have hinl' : ∀ {g : K₂.OrdTriangle ⊕ ι}, T'.colours Y g = none → ∃ t, g = Sum.inl t := by
    rintro (t | j) hg
    exacts [⟨t, rfl⟩, absurd hg (Option.some_ne_none _)]
  obtain ⟨t, ht⟩ := hinl (g := T.face dT) ((hY₁ _).trans hnone₁)
  obtain ⟨u, hu⟩ := hinl (g := T.face (T.toMap.flip dT))
    ((hY₁ _).trans ((congrArg Y₀ hc₁.faceMap_face_flip).trans hnone₁))
  obtain ⟨t', ht'⟩ := hinl' (g := T'.face dT') ((hY₂ _).trans hnone₂)
  obtain ⟨u', hu'⟩ := hinl' (g := T'.face (T'.toMap.flip dT'))
    ((hY₂ _).trans ((congrArg Y₀ hc₂.faceMap_face_flip).trans hnone₂))
  obtain ⟨wt, -, wt₂, -, -⟩ := triangle_cycle T ht
  obtain ⟨wu, -, wu₂, -, -⟩ := triangle_cycle T hu
  obtain ⟨wt', -, wt₂', -, -⟩ := triangle_cycle T' ht'
  obtain ⟨wu', -, wu₂', -, -⟩ := triangle_cycle T' hu'
  rw [hdTu, hdT] at wt₂
  rw [hdTu', hdT'] at wt₂'
  rw [hdTw, show (T.toMap.flip dT).1 = (e (π 3), e (π 1)) from
    Prod.ext (Prod.ext_iff.1 hdT).2 (Prod.ext_iff.1 hdT).1] at wu₂
  rw [hdTw', show (T'.toMap.flip dT').1 = (e' (π 2), e' (π 0)) from
    Prod.ext (Prod.ext_iff.1 hdT').2 (Prod.ext_iff.1 hdT').1] at wu₂'
  dsimp only at wt₂ wt₂' wu₂ wu₂'
  -- the quadrilateral of the common decomposition
  set new := hc₁.1.faceMap (T.toMap.face dT) with hnew
  have hu₀ : ι₁ (b₀.1 new) = (T.toMap.rot⁻¹ * T.toMap.flip) dT := hc₁.new_faceMap
  have hwalk₀ := hc₁.map_walk_new new hu₀
  rw [wt, show walk T.toMap (T.toMap.flip dT) = _ from wu] at hwalk₀
  simp only [List.tail_cons, List.cons_append, List.nil_append, List.map_eq_cons_iff,
    List.map_eq_nil_iff] at hwalk₀
  obtain ⟨a₀, _, hw₀, i₀, a₁, _, rfl, i₁, a₂, _, rfl, i₂, a₃, _, rfl, i₃, rfl⟩ := hwalk₀
  obtain ⟨ha₀, hstep⟩ := walk_four hw₀
  have hdart : ∀ (x : D₀) (d' : K₂.Dart) (a b : Fin 4), (ι₁ x).1 = (e a, e b) →
      d'.1 = (e' a, e' b) → ι₂ x = d' := fun x d' a b h₁ h₂ => Subtype.ext (Prod.ext
    (hq'.injective (by rw [← (hι x).1, h₁, h₂]; exact hcorner a))
    (hq'.injective (by rw [← (hι x).2, h₁, h₂]; exact hcorner b)))
  have j₁ := hdart a₁ _ (π 2) (π 1) (by rw [i₁]; exact wt₂) hdTu'
  have j₂ := hdart a₂ _ (π 1) (π 0) (by rw [i₂]; exact hdTw) wt₂'
  have j₃ := hdart a₃ _ (π 0) (π 3) (by rw [i₃]; exact wu₂) hdTw'
  have j₀ := hdart a₀ _ (π 3) (π 2) (by rw [i₀]; exact hdTu) wu₂'
  have hu₁ : ι₂ (b₀'.1 (hc₂.1.faceMap (T'.toMap.face dT'))) =
      (T'.toMap.rot⁻¹ * T'.toMap.flip) dT' := hc₂.new_faceMap
  have hnew₂ : hc₂.1.faceMap (T'.toMap.face dT') = new := by
    have h₁ : b₀'.1 (hc₂.1.faceMap (T'.toMap.face dT')) = a₁ :=
      hc₂.1.injective (hu₁.trans j₁.symm)
    rw [← b₀'.2 (hc₂.1.faceMap (T'.toMap.face dT')), h₁, ← b₀.2 new]
    exact (mem_walk_iff _ _ _).1 (by rw [hw₀]; simp)
  have hb₁' : b₀'.1 new = a₁ := by
    rw [← hnew₂]
    exact hc₂.1.injective (hu₁.trans j₁.symm)
  have hw₁ : walk M₀ (b₀'.1 new) = [a₁, a₂, a₃, a₀] := by
    refine List.map_injective_iff.2 hc₂.1.injective ?_
    rw [hc₂.map_walk_new new (by rw [hb₁', j₁]; rfl), wt',
      show walk T'.toMap (T'.toMap.flip dT') = _ from wu']
    simp only [List.map_cons, List.map_nil, j₀, j₁, j₂, j₃, List.tail_cons, List.cons_append,
      List.nil_append]
  refine hom_ext_insertAt k T Y fun x => PiTensorProduct.ext (MultilinearMap.ext fun a => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
  obtain ⟨e01, e12, e23, e03, lx, σ₀, σ₂, hz⟩ := exists_reads k hK
    (x.restrict e h.source_pushout.strictMono_left h.source_pushout.image_left_mem k)
  choose glue hglue using fun (y : LabelledState k C LW)
      (hy : y.restrict W.source W.source_strictMono W.image_source_mem k =
        x.restrict e h.source_pushout.strictMono_left h.source_pushout.image_left_mem k) =>
    h.source_pushout.exists_restrict_eq x y hy.symm
  -- the two sides
  let Φ := cutVertex k T Y hc₁ hb₁ hY₁ hnone₁ x a
  let l₀ : E₀ → SimpleClass C := fun ed => x.1 (hc₁.1.edgeMap ed)
  let Ψ : ∀ f, 𝟙_ C ⟶ discWord (Y₀ f) (boundaryWord M₀ o₀ b₀'.1 (fun ed => (l₀ ed).out) f) :=
    fun f => discWordTurn (leg M₀ o₀ fun ed => (l₀ ed).out) ((b₀.2 f).trans (b₀'.2 f).symm)
      (Y₀ f) (fun hf => hb₀ f fun hn => hf (hn ▸ hnone₁)) (Φ f)
  let L₀ : LinearOrder (Fin 4) := LinearOrder.lift' π π.injective
  have hfe : @StrictMono (Fin 4) (Fin n₁) L₀.toPreorder _ fun a => e (π a) :=
    fun _ _ hab => h.source_pushout.strictMono_left hab
  have hfe' : @StrictMono (Fin 4) (Fin n₂) L₀.toPreorder _ fun a => e' (π a) :=
    fun _ _ hab => h.target_pushout.strictMono_left hab
  let j₀' : SimpleClass C := SimpleClass.unit k C
  obtain ⟨hχ, hs⟩ := Reads.lift k h.source_pushout hL (hz j₀' σ₀ σ₀)
  have hleg : ∀ {p r : Fin 4} {v : D₀}, (ι₁ v).1 = (e (π p), e (π r)) →
      (modelEdges k (quadLabels e01 e12 e23 e03 lx j₀')).obj r p =
        leg M₀ o₀ (fun ed => (l₀ ed).out) v :=
    fun {p r v} hv => (modelObj_eq_leg k T x.1 hfe _ hχ hv).trans
      (hc₁.obj_eq (fun b ed => signed b (x.1 ed).out) v).symm
  have l23 := hleg (v := a₀) (p := 3) (r := 2) (by rw [i₀]; exact hdTu)
  have l12 := hleg (v := a₁) (p := 2) (r := 1) (by rw [i₁]; exact wt₂)
  have l01 := hleg (v := a₂) (p := 1) (r := 0) (by rw [i₂]; exact hdTw)
  have l30 := hleg (v := a₃) (p := 0) (r := 3) (by rw [i₃]; exact wu₂)
  have e₀ : ((modelEdges k (quadLabels e01 e12 e23 e03 lx j₀')).obj 2 3 ⊗
      ((modelEdges k (quadLabels e01 e12 e23 e03 lx j₀')).obj 1 2 ⊗
        ((modelEdges k (quadLabels e01 e12 e23 e03 lx j₀')).obj 0 1 ⊗
          ((modelEdges k (quadLabels e01 e12 e23 e03 lx j₀')).obj 3 0 ⊗ 𝟙_ C))) : C) =
      listObj (leg M₀ o₀ fun ed => (l₀ ed).out) (walk M₀ (b₀.1 new)) := by
    rw [hw₀, l23, l12, l01, l30]
  have e₁ : ((modelEdges k (quadLabels e01 e12 e23 e03 lx j₀')).obj 1 2 ⊗
      ((modelEdges k (quadLabels e01 e12 e23 e03 lx j₀')).obj 0 1 ⊗
        ((modelEdges k (quadLabels e01 e12 e23 e03 lx j₀')).obj 3 0 ⊗
          ((modelEdges k (quadLabels e01 e12 e23 e03 lx j₀')).obj 2 3 ⊗ 𝟙_ C))) : C) =
      listObj (leg M₀ o₀ fun ed => (l₀ ed).out) (walk M₀ (b₀'.1 new)) := by
    rw [hw₁, l23, l12, l01, l30]
  have e₂ := e₁.trans (TuraevViro.Excision.discWord_of_eq_none hnone₁ _).symm
  -- the old quadrilateral, turned
  have hold : Ψ new = oldCut k e01 e12 e23 e03 lx σ₀ σ₂ j₀' σ₀ σ₀ ≫ eqToHom e₂ := by
    show discWordTurn _ _ _ _ (cutVertex k T Y hc₁ hb₁ hY₁ hnone₁ x a new) = _
    rw [cutVertex_of_quad k T Y hc₁ hb₁ hY₁ hnone₁ x a hfe
      (quadLabels e01 e12 e23 e03 lx j₀') hχ (quadStates k σ₀ σ₂ σ₀ σ₀) hs hu₀ (x := 1) (y := 3)
      (u := 2) (w := 0) (by decide) (by decide) (by decide) (by decide) (by decide) hdT hdTu hdTw
      (e₀.trans (TuraevViro.Excision.discWord_of_eq_none hnone₁ _).symm)]
    rw [← eqToHom_trans e₀ (TuraevViro.Excision.discWord_of_eq_none hnone₁ _).symm,
      ← Category.assoc, discWordTurn_of_none _ _ hnone₁ _ _ _
        (TuraevViro.Excision.discWord_of_eq_none hnone₁ _).symm,
      turnWalk_eq_turnList_singleton M₀ _ _ (by rw [hb₁']; exact hstep)
        (fun hh => by
          have := congrArg ι₁ hh
          rw [hb₁', ← ha₀, i₁, i₀] at this
          exact hne₂₃ ((congrArg Prod.fst wt₂).symm.trans
            ((congrArg (fun d : K₁.Dart => d.1.1) this).trans (congrArg Prod.fst hdTu))))
        (rest := [a₁, a₂, a₃]) (by rw [hw₀, ha₀]; rfl) (by rw [hw₁, ha₀]; rfl),
      turnList_four _ _ _ (by rw [← ha₀]; exact l23) l12 l01 l30 e₀ e₁]
    rw [Category.assoc, eqToHom_trans]
    rfl
  -- the sum over the states of the tetrahedron
  let L := (discLabelIncl k M₀ o₀ b₀' Y₀ l₀ ∘ₗ (PiTensorProduct.tprod k).toLinearMap Ψ new) ∘ₗ
    Linear.rightComp k (𝟙_ C) (eqToHom e₂)
  have hsq : ∀ j : SimpleClass C, PivotalCategoryB.scalarDim k j.out = r.1 j * r.1 j := fun j =>
    by rw [← sq, sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 j)]
  let N : SimpleClass C → StateIndex k C → StateIndex k C → (𝟙_ C ⟶
      (modelEdges k (quadLabels e01 e12 e23 e03 lx j₀')).obj 1 2 ⊗
        ((modelEdges k (quadLabels e01 e12 e23 e03 lx j₀')).obj 0 1 ⊗
          ((modelEdges k (quadLabels e01 e12 e23 e03 lx j₀')).obj 3 0 ⊗
            ((modelEdges k (quadLabels e01 e12 e23 e03 lx j₀')).obj 2 3 ⊗ 𝟙_ C)))) :=
    fun j q p => newCut k e01 e12 e23 e03 lx σ₀ σ₂ j p q
  have hflip : oldCut k e01 e12 e23 e03 lx σ₀ σ₂ j₀' σ₀ σ₀ =
      ∑ j : SimpleClass C, PivotalCategoryB.scalarDim k j.out • ∑ q : StateIndex k C,
        ∑ p : StateIndex k C,
          (modelEdges k (quadLabels e01 e12 e23 e03 lx j)).weightAt
              (modelState k (quadLabels e01 e12 e23 e03 lx j) (quadStates k σ₀ σ₂ p q))
              false (id : Fin 4 → Fin 4) Function.injective_id • N j q p :=
    oldCut_eq_sum_newCut k e01 e12 e23 e03 lx σ₀ σ₂ j₀' σ₀ σ₀
  have hrhs : rebaseState k (base := b₀) (base' := b₀') o₀ Y₀
      (fun f hf => hb₀ f fun hn => hf (hn ▸ hnone₁)) ⟨r.1, r.2.1⟩
      (eraseCut k T Y hc₁ hb₁ hY₁ hnone₁ ⟨r.1, r.2.1⟩
        (insertAt k T Y x (PiTensorProduct.tprod k a))) =
      ∑ j : SimpleClass C, ∑ q : StateIndex k C, ∑ p : StateIndex k C,
        (r.1 lx * r.1 j * (modelEdges k (quadLabels e01 e12 e23 e03 lx j)).weightAt
            (modelState k (quadLabels e01 e12 e23 e03 lx j) (quadStates k σ₀ σ₂ p q))
            false (id : Fin 4 → Fin 4) Function.injective_id * r.1 j) •
          L (N j q p) := by
    have hlx : x.1 (T.toMap.edge dT) = lx := by
      rcases hedge dT with hh | hh
      · exact hχ _ 1 3 (hh.trans hdT)
      · exact hχ _ 3 1 (hh.trans (Prod.ext (Prod.ext_iff.1 hdT).2 (Prod.ext_iff.1 hdT).1))
    rw [eraseCut_insertAt, map_smul, rebaseState_tprod]
    show r.1 (x.1 (T.toMap.edge dT)) •
      discLabelIncl k M₀ o₀ b₀' Y₀ l₀ (PiTensorProduct.tprod k Ψ) = _
    rw [hlx, ← Function.update_eq_self new Ψ, hold]
    show r.1 lx • L (oldCut k e01 e12 e23 e03 lx σ₀ σ₂ j₀' σ₀ σ₀) = _
    rw [hflip]
    simp only [map_sum, map_smul, Finset.smul_sum, smul_smul, hsq]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun p _ => ?_
    congr 1
    ring
  rw [hrhs]
  refine (congrArg _ (LinearMap.congr_fun (partialMap_insertAt k h Y r D x glue hglue)
    (PiTensorProduct.tprod k a))).trans ?_
  rw [LinearMap.sum_apply, map_sum]
  let G : LabelledState k C LW → _ := fun y =>
    eraseCut k T' Y hc₂ hb₂ hY₂ hnone₂ ⟨r.1, r.2.1⟩
      ((dite (y.restrict W.source W.source_strictMono W.image_source_mem k =
          x.restrict e h.source_pushout.strictMono_left h.source_pushout.image_left_mem k)
        (fun hy => W.stateWeight k ⟨r.1, r.2.1⟩ D y • (insertAt k T' Y (h.second k (glue y hy)) ∘ₗ
          discTransport k (a := T.discSides Y x.1)
            (b := T'.discSides Y (h.second k (glue y hy)).1)
            fun j => (T.discSides_congr Y (congrArg Sigma.fst (hglue y hy).1.symm) j).trans
              (TuraevViro.Excision.discSides_mapEdge_eq T T' h.source_pushout.strictMono_inl
                h.target_pushout.strictMono_inl h.source_pushout.image_inl_mem
                h.target_pushout.image_inl_mem Y h.disc_sides (glue y hy).1 j)))
        fun _ => 0) (PiTensorProduct.tprod k a))
  refine (Finset.sum_congr rfl fun y _ => ?_).trans (sum_inner_eq k hK hL W.source_strictMono
    W.image_source_mem _ hz G _ (fun y j qS pS hy hyz => ?_) fun j qS pS hbad => ?_)
  · by_cases hy : y.restrict W.source W.source_strictMono W.image_source_mem k =
        x.restrict e h.source_pushout.strictMono_left h.source_pushout.image_left_mem k
    · rw [if_pos hy]
    · rw [if_neg hy, dif_neg hy, LinearMap.zero_apply, map_zero]
  · -- a labelled state of the tetrahedron
    simp only [G, dif_pos hyz, LinearMap.smul_apply, LinearMap.comp_apply, map_smul,
      stateWeight_eq_weightAt k hK hK' hL hQ W _ D y hy]
    rw [discTransport, PiTensorProduct.map_tprod, eraseCut_insertAt]
    obtain ⟨hgx, hgy⟩ := hglue y hyz
    obtain ⟨hχ', hs'⟩ := Reads.lift k h.target_pushout hL (z := h.second k (glue y hyz))
      (π := π) (χ := quadLabels e01 e12 e23 e03 lx j) (s := quadStates k σ₀ σ₂ pS qS) (by
        rw [h.target_pushout.restrict_restrict_eq (glue y hyz)]
        have hy' : Reads k π (h.inner k (glue y hyz)) (quadLabels e01 e12 e23 e03 lx j)
            (quadStates k σ₀ σ₂ pS qS) := by rw [show h.inner k (glue y hyz) = y from hgy]; exact hy
        refine ⟨fun ed a b hed => ?_, fun tr a b c htr => ?_⟩
        · exact hy'.1 (mapEdge W.target W.target_strictMono W.image_target_mem ed) a b (by
            show (W.target ed.1.1, W.target ed.1.2) = _
            rw [hid W.target_strictMono]; exact hed)
        · exact hy'.2 (mapTriangle W.target W.target_strictMono W.image_target_mem tr) a b c (by
            show (W.target tr.1.1, W.target tr.1.2.1, W.target tr.1.2.2) = _
            rw [hid W.target_strictMono]; exact htr))
    have hj : (h.second k (glue y hyz)).1 (T'.toMap.edge dT') = j := by
      rcases hedge dT' with hh | hh
      · exact hχ' _ 0 2 (hh.trans hdT')
      · exact hχ' _ 2 0 (hh.trans (Prod.ext (Prod.ext_iff.1 hdT').2 (Prod.ext_iff.1 hdT').1))
    rw [hj, smul_smul]
    congr 1
    -- the same labels
    have hlab : ∀ ed, (h.second k (glue y hyz)).1 (hc₂.1.edgeMap ed) = l₀ ed := fun ed => by
      obtain ⟨v, rfl⟩ := M₀.edge_surjective ed
      simp only [l₀, hc₂.1.edgeMap_edge, hc₁.1.edgeMap_edge, ← hgx]
      refine congrArg (glue y hyz).1 (Subtype.ext ?_)
      have h₁ := (hι v).1
      have h₂ := (hι v).2
      show (q' (Dart.edge (ι₂ v)).1.1, q' (Dart.edge (ι₂ v)).1.2) =
        (q (Dart.edge (ι₁ v)).1.1, q (Dart.edge (ι₁ v)).1.2)
      rcases lt_or_gt_of_ne (ι₁ v).2.1 with hlt | hlt
      · have hlt' : (ι₂ v).1.1 < (ι₂ v).1.2 := hq'.lt_iff_lt.1 (h₁ ▸ h₂ ▸ hq hlt)
        rw [show (Dart.edge (ι₂ v)).1 = (ι₂ v).1 from congrArg Subtype.val (dif_pos hlt'),
          show (Dart.edge (ι₁ v)).1 = (ι₁ v).1 from congrArg Subtype.val (dif_pos hlt), h₁, h₂]
      · have hlt' : (ι₂ v).1.2 < (ι₂ v).1.1 := hq'.lt_iff_lt.1 (h₁ ▸ h₂ ▸ hq hlt)
        rw [show (Dart.edge (ι₂ v)).1 = ((ι₂ v).1.2, (ι₂ v).1.1) from
            congrArg Subtype.val (dif_neg hlt'.not_gt),
          show (Dart.edge (ι₁ v)).1 = ((ι₁ v).1.2, (ι₁ v).1.1) from
            congrArg Subtype.val (dif_neg hlt.not_gt), h₁, h₂]
    show _ = discLabelIncl k M₀ o₀ b₀' Y₀ l₀
      (PiTensorProduct.tprod k (Function.update Ψ new
        (newCut k e01 e12 e23 e03 lx σ₀ σ₂ j pS qS ≫ eqToHom e₂)))
    refine discLabelIncl_tprod_congr k M₀ o₀ b₀' Y₀ (funext hlab) _ _ fun f => ?_
    by_cases hf : f = new
    · subst hf
      rw [Function.update_self, cutVertex_of_quad k T' Y hc₂ hb₂ hY₂ hnone₂ _ _ hfe'
        (quadLabels e01 e12 e23 e03 lx j) hχ' (quadStates k σ₀ σ₂ pS qS) hs'
        (by rw [hb₁', j₁]) (x := 0) (y := 2) (u := 1) (w := 3) (by decide) (by decide)
        (by decide) (by decide) (by decide) hdT' hdTu' hdTw'
        (e₂.trans (by simp only [hlab]))]
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))
    · rw [Function.update_of_ne hf]
      show _ = discWordTurn _ _ _ _ (Φ f)
      rw [discWordTurn_of_base_eq _ (hb₀ f hf)]
      have hx₁ : ι₁ (b₀.1 f) ≠ (T.rot⁻¹ * Dart.flip K₁) dT :=
        fun hh => hf (hc₁.eq_faceMap_of_new f hh)
      have hx₂ : ι₂ (b₀'.1 f) ≠ (T'.rot⁻¹ * Dart.flip K₂) dT' :=
        fun hh => hf ((hc₂.eq_faceMap_of_new f hh).trans hnew₂)
      have hv := hι (b₀.1 f)
      nth_rw 2 [hb₀ f hf] at hv
      nth_rw 3 [hb₀ f hf] at hv
      have hheads : ∀ j : ι, q (T.base.1 (Sum.inr j)).1.1 = q' (T'.base.1 (Sum.inr j)).1.1 ∧
          q (T.base.1 (Sum.inr j)).1.2 = q' (T'.base.1 (Sum.inr j)).1.2 := fun j => by
        have hs := congrArg List.head? (h.disc_sides j)
        rw [List.head?_map, List.head?_map, hhead, hhead] at hs
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
        exact hs
      have hbase₁ := hc₁.base_old f hx₁
      have hbase₂ := hc₂.base_old f hx₂
      rcases hcase : T.face (ι₁ (b₀.1 f)) with t | jd
      · rcases hcase' : T'.face (ι₂ (b₀'.1 f)) with t' | jd'
        · -- a common triangle
          have hn₁ := map_next_of_map_walk ι₁
            (by rw [hc₁.map_walk_old f hx₁, hbase₁]; exact (triangle_cycle T hcase).1)
          have hn₂ := map_next_of_map_walk ι₂
            (by rw [hc₂.map_walk_old f hx₂, hbase₂]; exact (triangle_cycle T' hcase').1)
          rw [← hb₀ f hf] at hn₂
          have hn : q ((T.rot⁻¹ * Dart.flip K₁) (ι₁ (b₀.1 f))).1.2 =
              q' ((T'.rot⁻¹ * Dart.flip K₂) (ι₂ (b₀'.1 f))).1.2 := by
            rw [← hn₁, ← hb₀ f hf, ← hn₂]
            exact (hι _).2
          have hT := corners_eq_of_sides T T' hq hq' hcase hcase' hv hn
          have hst : stateIndex k x.1 t (x.2 t) = stateIndex k (h.second k (glue y hyz)).1 t'
              ((h.second k (glue y hyz)).2 t') := by
            refine (congrArg (fun z : LabelledState k C K₁ => stateIndex k z.1 t (z.2 t))
              hgx).symm.trans ?_
            exact congrArg (fun T => stateIndex k (glue y hyz).1 T ((glue y hyz).2 T))
              (Subtype.ext (Prod.ext hT.1 (Prod.ext hT.2.1 hT.2.2)) :
                mapTriangle q hq h.source_pushout.image_inl_mem t =
                  mapTriangle q' hq' h.target_pushout.image_inl_mem t')
          show _ = cutVertex k T Y hc₁ hb₁ hY₁ hnone₁ x a f ≫ _
          obtain ⟨ea, hea⟩ := cutVertex_of_triangle k T' Y hc₂ hb₂ hY₂ hnone₂
            (h.second k (glue y hyz)) _ hx₂ hcase' ((T'.face_side t').trans hcase'.symm)
          obtain ⟨eb, heb⟩ := cutVertex_of_triangle k T Y hc₁ hb₁ hY₁ hnone₁ x a hx₁ hcase
            ((T.face_side t).trans hcase.symm)
          rw [hea, heb,
            ← turnWalk_triangleStateVector_eq k T T' hq hq' x.1 _ t t' _ _ hst hcase hcase' hv hn
              ((T.face_side t).trans hcase.symm) ((T'.face_side t').trans hcase'.symm)
              (eb.trans ((show discWord (Y₀ f)
                  (boundaryWord M₀ o₀ b₀.1 (fun ed => (l₀ ed).out) f) = discWord (Y₀ f)
                  (boundaryWord M₀ o₀ b₀'.1
                    (fun ed => ((h.second k (glue y hyz)).1 (hc₂.1.edgeMap ed)).out) f) by
                simp only [boundaryWord, hb₀ f hf, hlab]).trans ea.symm))]
          simp only [Category.assoc, eqToHom_trans]
        · exfalso
          have hd : ι₁ (b₀.1 f) = T.base.1 (Sum.inr jd') := by
            have h' : ι₂ (b₀'.1 f) = T'.base.1 (Sum.inr jd') := by
              rw [hb₂, ← hcase']; exact hbase₂.symm
            refine Subtype.ext (Prod.ext (hq.injective ?_) (hq.injective ?_))
            · rw [hv.1, h', (hheads jd').1]
            · rw [hv.2, h', (hheads jd').2]
          rw [hd, show T.face (T.base.1 (Sum.inr jd')) = _ from T.base.2 _] at hcase
          exact Sum.inr_ne_inl hcase
      · have hd : ι₁ (b₀.1 f) = T.base.1 (Sum.inr jd) := by
          rw [hb₁, ← hcase]; exact hbase₁.symm
        have hd' : ι₂ (b₀'.1 f) = T'.base.1 (Sum.inr jd) := by
          refine Subtype.ext (Prod.ext (hq'.injective ?_) (hq'.injective ?_))
          · rw [← hv.1, hd, (hheads jd).1]
          · rw [← hv.2, hd, (hheads jd).2]
        have hcase' : T'.face (ι₂ (b₀'.1 f)) = Sum.inr jd := by rw [hd']; exact T'.base.2 _
        show _ = cutVertex k T Y hc₁ hb₁ hY₁ hnone₁ x a f ≫ _
        obtain ⟨ea, hea⟩ := cutVertex_of_disc k T' Y hc₂ hb₂ hY₂ hnone₂
          (h.second k (glue y hyz)) _ hx₂ hcase'
        obtain ⟨eb, heb⟩ := cutVertex_of_disc k T Y hc₁ hb₁ hY₁ hnone₁ x a hx₁ hcase
        rw [hea, heb]
        simp only [Linear.rightComp_apply, Category.assoc, eqToHom_trans]
  · -- states that do not fit
    obtain ⟨p₀, p₁, p₂, h₀₁, h₁₂, hne⟩ := hbad
    have hne₀ : p₀ ≠ p₁ ∧ p₀ ≠ p₂ ∧ p₁ ≠ p₂ :=
      ⟨fun hh => h₀₁.ne (congrArg π hh), fun hh => (h₀₁.trans h₁₂).ne (congrArg π hh),
        fun hh => h₁₂.ne (congrArg π hh)⟩
    have hm : 2 - (p₀ + p₁ + p₂) = 1 ∨ 2 - (p₀ + p₁ + p₂) = 3 := by
      by_contra hm
      apply hne
      have hmem : ({π p₀, π p₁, π p₂} : Finset (Fin 4)) ∈ KS.faces := by
        rw [hK]
        refine ⟨Finset.insert_nonempty _ _, ?_⟩
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
          Finset.mem_singleton, π.injective.eq_iff]
        have key : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
            ¬(2 - (a + b + c) = 1 ∨ 2 - (a + b + c) = 3) →
            ((a = 1 ∨ a = 2 ∨ a = 3) ∧ (b = 1 ∨ b = 2 ∨ b = 3) ∧ (c = 1 ∨ c = 2 ∨ c = 3)) ∨
              ((a = 0 ∨ a = 1 ∨ a = 3) ∧ (b = 0 ∨ b = 1 ∨ b = 3) ∧
                (c = 0 ∨ c = 1 ∨ c = 3)) := by decide
        exact key p₀ p₁ p₂ hne₀.1 hne₀.2.1 hne₀.2.2 hm
      obtain ⟨hze, hzt⟩ := hz j pS qS
      let tt : KS.OrdTriangle := ⟨(π p₀, π p₁, π p₂), h₀₁, h₁₂, hmem⟩
      rw [hzt tt p₀ p₁ p₂ rfl]
      exact Prod.ext (hze _ p₁ p₂ rfl) (Prod.ext (hze _ p₀ p₂ rfl) (hze _ p₀ p₁ rfl))
    have hzero : newCut k e01 e12 e23 e03 lx σ₀ σ₂ j pS qS = 0 := by
      have hstate : ∀ {u v w : Fin 4} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w),
          2 - (u + v + w) = 2 - (p₀ + p₁ + p₂) →
          modelState k (quadLabels e01 e12 e23 e03 lx j) (quadStates k σ₀ σ₂ pS qS) u v w huv
            huw hvw = 0 := fun {u v w} huv huw hvw hsum => by
        refine modelState_eq_zero k _ _ huv huw hvw fun a b c hab hbc hset => ?_
        have ma : a = u ∨ a = v ∨ a = w := by
          simpa using hset.subset (Set.mem_insert a _)
        have mb : b = u ∨ b = v ∨ b = w := by
          simpa using hset.subset (Set.mem_insert_of_mem a (Set.mem_insert b _))
        have mc : c = u ∨ c = v ∨ c = w := by
          simpa using hset.subset
            (Set.mem_insert_of_mem a (Set.mem_insert_of_mem b (Set.mem_singleton c)))
        have key : ∀ a b c u v w : Fin 4, a ≠ b → a ≠ c → b ≠ c → (a = u ∨ a = v ∨ a = w) →
            (b = u ∨ b = v ∨ b = w) → (c = u ∨ c = v ∨ c = w) →
            2 - (a + b + c) = 2 - (u + v + w) := by
          intro a b c u v w h₁ h₂ h₃ ha hb hc
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
            rcases hc with rfl | rfl | rfl <;>
            first
              | exact absurd rfl h₁
              | exact absurd rfl h₂
              | exact absurd rfl h₃
              | exact congrArg (2 - ·) (by ac_rfl)
        obtain ⟨rfl, rfl, rfl⟩ := sorted_unique (π := π) hab hbc h₀₁ h₁₂
          ((key a b c u v w (fun hh => (show π a < π b from hab).ne (congrArg π hh))
            (fun hh => ((show π a < π b from hab).trans hbc).ne (congrArg π hh))
            (fun hh => (show π b < π c from hbc).ne (congrArg π hh)) ma mb mc).trans hsum)
        exact hne
      rcases hm with hm | hm
      · simp only [newCut, hstate (u := 3) (v := 0) (w := 2) (by decide) (by decide) (by decide)
          (Eq.trans (by decide) hm.symm), cornerVertex]
        simp
      · simp only [newCut, hstate (u := 1) (v := 2) (w := 0) (by decide) (by decide) (by decide)
          (Eq.trans (by decide) hm.symm), cornerVertex, contractLeg]
        simp
    exact (congrArg (_ • ·) ((congrArg L hzero).trans L.map_zero)).trans (smul_zero _)

end ShortProofs.TuraevViroExtended
