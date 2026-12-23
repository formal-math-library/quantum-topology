import Canon.Lemmas.SSet.SpacesNerve.VertexEdges
import Canon.Lemmas.SSet.CoconeSpaceAltSlice

/-!
# Components of the apex of a finite colimit of spaces

The apex of a colimit cocone, in the Kan part of the coherent nerve of simplicial sets, of a
finite diagram whose values have finitely many components has finitely many components: a
component that no leg meets could be collapsed, giving a second endomorphism of the cocone.

## Main results

* `NerveComponents.finite_π₀_coconeApex`.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Limits Opposite SSet CoherentNerve

noncomputable section

namespace NerveComponents

/-- The pointwise minimum of two maps to `Δ[1]`. -/
def minOne.{w} {L : SSet.{w}} (f g : L ⟶ Δ[1]) : L ⟶ Δ[1] :=
  lift f g ≫
    { app := fun _ ↦ ↾fun x ↦ stdSimplex.objEquiv.symm (SimplexCategory.mkHom
        ⟨fun i ↦
          min ((stdSimplex.objEquiv x.1).toOrderHom i) ((stdSimplex.objEquiv x.2).toOrderHom i),
          fun _ _ h ↦ min_le_min (OrderHom.monotone _ h) (OrderHom.monotone _ h)⟩)
      naturality := fun _ _ _ ↦ rfl }

/-- A transfer that fixes a simplex of maps to the apex keeps it. -/
theorem sigma_apexApp_of_fixed {C : Type (u + 1)} [Category.{u} C] [SimplicialCategory C]
    {m : C} (T : ApexTransfer m m) {ε ε' : Fin 2} (hε : ε = 0) (hε' : ε' = 1) (hle : ε ≤ ε')
    {x y : C} (hx : ε = 0 → T.P x) (hy : ε' = 1 → y = m) {d : SimplexCategoryᵒᵖ}
    (w : (sHom x y).obj d)
    (hfix : ∀ w' : (sHom x m).obj d,
      (⟨x, m, w'⟩ : Σ A B : C, (sHom A B).obj d) = ⟨x, y, w⟩ → T.map (hx hε) w' = w') :
    (⟨_, _, T.apexApp ε ε' hle hx hy w⟩ : Σ A B : C, (sHom A B).obj d) = ⟨x, y, w⟩ := by
  subst hε hε'
  obtain rfl := hy rfl
  exact congrArg (fun z => (⟨x, _, z⟩ : Σ A B : C, (sHom A B).obj d)) (hfix w rfl)

/-- The component map of a simplex misses what the component map of a vertex with the same
ends misses. -/
theorem image_ne_of_sigma {A B Y : SSet.{u}} {d : SimplexCategoryᵒᵖ} {q : π₀ Y}
    {w : (sHom A B).obj d} {w₀ : (sHom A B).obj (op ⦋0⦌)}
    (himg : ∀ a, image w a = image w₀ a)
    (hq : ∀ w₁ : (sHom A Y).obj (op ⦋0⦌),
      (⟨A, B, w₀⟩ : Σ A B : SSet.{u}, (sHom A B).obj (op ⦋0⦌)) = ⟨A, Y, w₁⟩ →
        ∀ a, image w₁ a ≠ q)
    (w' : (sHom A Y).obj d)
    (hw : (⟨A, Y, w'⟩ : Σ A B : SSet.{u}, (sHom A B).obj d) = ⟨A, B, w⟩) (a : A _⦋0⦌) :
    image w' a ≠ q := by
  obtain rfl : Y = B := congrArg (fun s => s.2.1) hw
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at hw
  subst hw
  rw [himg]
  exact hq w₀ rfl a

variable {K : SSet.{u + 1}} {p : K ⟶ (SpacesNerve.KanPart.{u} : SSet.{u + 1})}
  (c : (coconeSpace p) _⦋0⦌)

/-- The legs of a cocone, in the coherent nerve of simplicial sets. -/
def legs : (K ⊗ Δ[0]) ⊗ Δ[1] ⟶ SimplicialNerve SSet.{u} :=
  coconeSpaceCylinder (yonedaEquiv.symm c) ≫ (SpacesNerve.KanPart.{u}).ι

/-- The map at the apex is the apex of the cocone. -/
theorem vertexMap_coconeApex :
    vertexMap (coconeApex c) =
      yonedaEquiv.symm c ≫ pullback.snd _ _ ≫ (SpacesNerve.KanPart.{u}).ι := by
  have hz : yonedaEquiv.symm (coconeApex c) = yonedaEquiv.symm c ≫ pullback.snd _ _ := by
    refine yonedaEquiv.injective ?_
    rw [Equiv.apply_symm_apply, yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  rw [vertexMap, hz, Category.assoc]

/-- The legs end at the apex. -/
theorem ι₁_legs : ι₁ ≫ legs c = snd K Δ[0] ≫ vertexMap (coconeApex c) := by
  rw [legs, ← Category.assoc, ι₁_coconeSpaceCylinder, vertexMap_coconeApex]
  simp only [Category.assoc]

/-- The legs are constant at the apex over `1`. -/
theorem isConstantAtOne_legs (g : value (coconeApex c) ⟶ value (coconeApex c)) :
    (ApexTransfer.postcomp g).IsConstantAtOne (legs c) (snd _ _) :=
  ⟨fun _ _ => trivial, fun d x hx => by
    have ex : x = ι₁.app d x.1 :=
      Prod.ext rfl (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun i => hx ⟨i⟩))))
    rw [ex]
    exact (congrArg (fun φ : K ⊗ Δ[0] ⟶ _ => φ.app d x.1) (ι₁_legs c)).trans
      (vertexMap_app (coconeApex c) _)⟩

/-- The components of the apex met by the legs over one edge from `0` to `1`. -/
def hit (ε : ((K ⊗ Δ[0]) ⊗ Δ[1] : SSet.{u + 1}) _⦋1⦌) : Set (π₀ (value (coconeApex c))) :=
  {q | thr.{u} (snd (K ⊗ Δ[0]) Δ[1]) ε ⟨0⟩ = 0 ∧
    ∃ (A : SSet.{u}) (w : (sHom A (value (coconeApex c))).obj (op ⦋0⦌)),
      edgeValue ((legs c).app _ ε) = ⟨A, _, w⟩ ∧ q ∈ Set.range (image w)}

/-- The value at the source of an edge of the legs that starts over `0` is a value of the
diagram. -/
theorem finite_source (hp : ∀ k, Finite (π₀ (value (p.app _ k))))
    (ε : ((K ⊗ Δ[0]) ⊗ Δ[1] : SSet.{u + 1}) _⦋1⦌)
    (ht : thr.{u} (snd (K ⊗ Δ[0]) Δ[1]) ε ⟨0⟩ = 0) :
    Finite (π₀ (edgeValue ((legs c).app _ ε)).1) := by
  let a := (K ⊗ Δ[0] : SSet.{u + 1}).map (SimplexCategory.δ 1).op ε.1
  have hv : ((K ⊗ Δ[0]) ⊗ Δ[1] : SSet.{u + 1}).map (SimplexCategory.δ 1).op ε = ι₀.app _ a :=
    Prod.ext rfl (stdSimplex.obj₀Equiv.injective (by exact ht))
  have h1 : (edgeValue ((legs c).app _ ε)).1 = ((legs c).app _
      (((K ⊗ Δ[0]) ⊗ Δ[1] : SSet.{u + 1}).map (SimplexCategory.δ 1).op ε)).obj ⟨⟨0⟩⟩ := by
    rw [NatTrans.naturality_apply]
    rfl
  have h2 : ι₀ ≫ legs c = fst K Δ[0] ≫ p ≫ (SpacesNerve.KanPart.{u}).ι := by
    rw [legs, ← Category.assoc, ι₀_coconeSpaceCylinder, Category.assoc]
  rw [h1, hv]
  change Finite (π₀ (((ι₀ ≫ legs c).app _ a).obj ⟨⟨0⟩⟩))
  rw [h2]
  exact hp _

/-- The legs meet finitely many components over one edge. -/
theorem finite_hit (hp : ∀ k, Finite (π₀ (value (p.app _ k))))
    (ε : ((K ⊗ Δ[0]) ⊗ Δ[1] : SSet.{u + 1}) _⦋1⦌) : (hit c ε).Finite := by
  by_cases he : thr.{u} (snd (K ⊗ Δ[0]) Δ[1]) ε ⟨0⟩ = 0 ∧
      ∃ (A : SSet.{u}) (w : (sHom A (value (coconeApex c))).obj (op ⦋0⦌)),
        edgeValue ((legs c).app _ ε) = ⟨A, _, w⟩
  · obtain ⟨ht, A, w, hw⟩ := he
    have hA : Finite (π₀ A) := by
      obtain rfl : (edgeValue ((legs c).app _ ε)).1 = A := congrArg Sigma.fst hw
      exact finite_source c hp ε ht
    refine (finite_range_image w).subset ?_
    rintro q ⟨-, A', w', hw', hq⟩
    obtain ⟨rfl, hw'⟩ := Sigma.mk.inj (hw.symm.trans hw')
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at hw'
    rwa [hw']
  · refine Set.Finite.subset Set.finite_empty ?_
    rintro q ⟨ht, A, w, hw, -⟩
    exact (he ⟨ht, A, w, hw⟩).elim

variable {c}

/-- Collapsing a component that the legs miss keeps the legs. -/
theorem nerveMap_legs {q : π₀ (value (coconeApex c))} (hq : ∀ ε, q ∉ hit c ε)
    (y₁ : (value (coconeApex c)) _⦋0⦌) :
    (ApexTransfer.postcomp (collapse _ q y₁)).nerveMap (legs c) (snd _ _)
      (isConstantAtOne_legs c _) = legs c := by
  have H₀ := isConstantAtOne_legs c (collapse _ q y₁)
  ext d x
  refine enrichedFunctor_ext_of_sigma fun ⟨a⟩ ⟨b⟩ d' v => ?_
  have hab : a ≤ b := SimplicialThickening.Path.le ((v : ComposableArrows _ _).obj 0)
  refine ((ApexTransfer.postcomp _).functor_sigma (H₀.isApexed x) a b
    ((thr _ x).monotone hab) v).trans ?_
  rcases Fin.exists_fin_two.1 ⟨thr.{u} (snd (K ⊗ Δ[0]) Δ[1]) x a, rfl⟩ with ha | ha
  · rcases Fin.exists_fin_two.1 ⟨thr.{u} (snd (K ⊗ Δ[0]) Δ[1]) x b, rfl⟩ with hb | hb
    · exact ApexTransfer.sigma_apexApp_zero ha hb _ _ _ _
    · refine sigma_apexApp_of_fixed _ ha hb _ _ _ _ fun w' hw' => ?_
      refine sComp_collapse w' fun z => ?_
      let θ : ⦋1⦌ ⟶ d.unop := SimplexCategory.mkOfLe a.down b.down
        (show a.down ≤ b.down from hab)
      refine image_ne_of_sigma (fun z' => image_map_app ((legs c).app d x) a b hab v z')
        (fun w₁ hw₁ z' hz' => hq (((K ⊗ Δ[0]) ⊗ Δ[1] : SSet.{u + 1}).map θ.op x)
          ⟨?_, _, w₁, ?_, ⟨z', hz'⟩⟩) w' hw' z
      · rw [thr_map]
        exact ha
      · rw [NatTrans.naturality_apply]
        exact (edgeValue_map ((legs c).app d x) θ a b hab rfl rfl).trans hw₁
  · refine (ApexTransfer.sigma_apexApp_one ha _ _ _ _).trans ?_
    exact ((H₀.isApexed x).top a b d' v ha
      (le_antisymm (Fin.le_last _) (ha ▸ (thr _ x).monotone hab))).symm

section Edge

variable (c) (g : value (coconeApex c) ⟶ value (coconeApex c))

/-- The projection of a square to the cylinder of the cocone. -/
abbrev squareProj : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ (K ⊗ Δ[0]) ⊗ Δ[1] :=
  (K ◁ stdSimplex.isTerminalObj₀.from Δ[1]) ▷ Δ[1]

/-- The part of the square that takes the new apex. -/
abbrev squareMark : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ Δ[1] := minOne (fst _ _ ≫ snd _ _) (snd _ _)

/-- The legs on the square are constant at the apex on the marked part. -/
theorem isConstantAtOne_square :
    (ApexTransfer.postcomp g).IsConstantAtOne (squareProj ≫ legs c) squareMark :=
  ⟨fun _ _ => trivial, fun d x hx => (isConstantAtOne_legs c g).top d (squareProj.app d x)
    fun a => le_antisymm (Fin.le_last _) ((hx a).symm.le.trans (min_le_right _ _))⟩

/-- The values of the legs are Kan complexes. -/
theorem kanComplex_legs {d : SimplexCategoryᵒᵖ} (x : ((K ⊗ Δ[0]) ⊗ Δ[1] : SSet.{u + 1}).obj d)
    (i : ULift.{u} (Fin (d.unop.len + 1))) : KanComplex (((legs c).app d x).obj ⟨i⟩) :=
  SpacesNerve.kanComplex_obj ((coconeSpaceCylinder (yonedaEquiv.symm c)).app d x) i

/-- The square of the cocone twisted by an endomap of the apex. -/
def square : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ (SpacesNerve.KanPart.{u} : SSet.{u + 1}) :=
  liftKan ((ApexTransfer.postcomp g).nerveMap _ _ (isConstantAtOne_square c g))
    (kanComplex_nerveMap (SpacesNerve.kanComplex_obj (coconeApex c) ⟨0⟩) _ _
      fun d x i => kanComplex_legs c (squareProj.app d x) i)

/-- The square starts at the diagram. -/
theorem ι₀_square : ι₀ ≫ square c g = fst K Δ[1] ≫ p := by
  refine (cancel_mono (SpacesNerve.KanPart.{u}).ι).1 ?_
  have e : (ι₀ ≫ square c g) ≫ (SpacesNerve.KanPart.{u}).ι = ι₀ ≫ squareProj ≫ legs c := by
    ext d x
    exact (ApexTransfer.postcomp g).nerveMap_app_of_zero (isConstantAtOne_square c g) _
      fun a => le_antisymm (min_le_right _ _) (Fin.zero_le _)
  have e2 : ι₀ ≫ squareProj = (K ◁ stdSimplex.isTerminalObj₀.from Δ[1]) ≫
      (ι₀ : K ⊗ Δ[0] ⟶ (K ⊗ Δ[0]) ⊗ Δ[1]) := rfl
  rw [e, reassoc_of% e2, legs, reassoc_of% (ι₀_coconeSpaceCylinder (yonedaEquiv.symm c))]
  rfl

/-- The square ends at the edge of the endomap. -/
theorem ι₁_square : ι₁ ≫ square c g = snd K Δ[1] ≫ twistEdge (coconeApex c) g := by
  refine (cancel_mono (SpacesNerve.KanPart.{u}).ι).1 ?_
  refine ((ApexTransfer.postcomp g).comp_nerveMap (isConstantAtOne_square c g) ι₁).trans
    ((nerveMap_congr _ _ ((isConstantAtOne_constEdge (coconeApex c) g).comp (snd K Δ[1]))
      ?_ ?_).trans ((ApexTransfer.postcomp g).comp_nerveMap
        (isConstantAtOne_constEdge (coconeApex c) g) (snd K Δ[1])).symm)
  · have e2 : ι₁ ≫ squareProj = (K ◁ stdSimplex.isTerminalObj₀.from Δ[1]) ≫
        (ι₁ : K ⊗ Δ[0] ⟶ (K ⊗ Δ[0]) ⊗ Δ[1]) := rfl
    rw [reassoc_of% e2, ι₁_legs]
    rfl
  · ext d x
    refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ ?_))
    exact funext fun i => min_eq_left (Fin.le_last _)

variable {c g}

/-- If an endomap keeps the legs, it is the value of an edge of the cocones from the cocone to
itself. -/
theorem exists_edge (habs : (ApexTransfer.postcomp g).nerveMap (legs c) (snd _ _)
    (isConstantAtOne_legs c g) = legs c) :
    ∃ E : Edge c c, edgeValue ((pullback.snd _ _ ≫ (SpacesNerve.KanPart.{u}).ι :
      coconeSpace p ⟶ SimplicialNerve SSet.{u}).app _ E.edge) =
        ⟨_, _, constSimplex g _⟩ := by
  obtain ⟨f, hfG, hfV⟩ := exists_coconeSpaceCylinder_eq (square c g) (twistEdge (coconeApex c) g)
    (ι₀_square c g) (ι₁_square c g)
  have hend : ∀ i : Fin 2,
      (const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1]) ≫ f = yonedaEquiv.symm c := by
    intro i
    let j : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1] := const (stdSimplex.obj₀Equiv.symm i)
    refine coconeSpace_hom_ext_cylinder ?_ ?_
    · rw [coconeSpaceCylinder_comp, hfG]
      refine (cancel_mono (SpacesNerve.KanPart.{u}).ι).1 ?_
      have eh : (K ◁ j) ▷ Δ[1] ≫ squareProj ≫ legs c = legs c := by
        have ej : j ≫ stdSimplex.isTerminalObj₀.from Δ[1] = 𝟙 _ :=
          stdSimplex.isTerminalObj₀.hom_ext _ _
        rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight,
          ← MonoidalCategory.whiskerLeft_comp, ej, MonoidalCategory.whiskerLeft_id,
          MonoidalCategory.id_whiskerRight, Category.id_comp]
      refine ((ApexTransfer.postcomp g).comp_nerveMap (isConstantAtOne_square c g)
        ((K ◁ j) ▷ Δ[1])).trans ?_
      fin_cases i
      · ext d x
        refine ((ApexTransfer.postcomp g).nerveMap_app_of_zero _ x fun a => ?_).trans
          (congrArg (fun φ : (K ⊗ Δ[0]) ⊗ Δ[1] ⟶ _ => φ.app d x) eh)
        exact le_antisymm (min_le_left _ _) (Fin.zero_le _)
      · refine (nerveMap_congr _ _ (isConstantAtOne_legs c g) eh ?_).trans habs
        ext d x
        refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ ?_))
        exact funext fun a => min_eq_right (Fin.le_last _)
    · rw [Category.assoc, hfV]
      refine (cancel_mono (SpacesNerve.KanPart.{u}).ι).1 ?_
      rw [Category.assoc (yonedaEquiv.symm c), ← vertexMap_coconeApex c]
      ext d x
      change _ = (vertexMap (coconeApex c)).app d x
      refine Eq.trans ?_ (vertexMap_app (coconeApex c) x).symm
      fin_cases i
      · exact ((ApexTransfer.postcomp g).nerveMap_app_of_zero (isConstantAtOne_constEdge _ g) _
          fun a => rfl).trans (vertexMap_app (coconeApex c) _)
      · exact (ApexTransfer.postcomp g).nerveMap_app_of_one (isConstantAtOne_constEdge _ g) _
          fun a => rfl
  have hvert : ∀ i : Fin 2, f.app _ (stdSimplex.obj₀Equiv.symm i) = c := fun i => by
    have := congrArg yonedaEquiv (hend i)
    rwa [yonedaEquiv_comp, yonedaEquiv_const, Equiv.apply_symm_apply] at this
  let E₀₁ : (Δ[1] : SSet.{u + 1}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 Δ[1])
  let E : Edge c c := Edge.mk (f.app _ E₀₁)
    (by
      rw [← hvert 0]
      refine (NatTrans.naturality_apply f (SimplexCategory.δ 1).op E₀₁).symm.trans ?_
      exact congrArg (f.app _) (stdSimplex.obj₀Equiv.injective rfl))
    (by
      rw [← hvert 1]
      refine (NatTrans.naturality_apply f (SimplexCategory.δ 0).op E₀₁).symm.trans ?_
      exact congrArg (f.app _) (stdSimplex.obj₀Equiv.injective rfl))
  refine ⟨E, ?_⟩
  have e : (pullback.snd _ _ ≫ (SpacesNerve.KanPart.{u}).ι :
      coconeSpace p ⟶ SimplicialNerve SSet.{u}).app _ E.edge =
      (twistEdge (coconeApex c) g ≫ (SpacesNerve.KanPart.{u}).ι).app _ E₀₁ :=
    congrArg (fun ψ : Δ[1] ⟶ _ => (ψ ≫ (SpacesNerve.KanPart.{u}).ι).app _ E₀₁) hfV
  rw [e]
  exact edgeValue_twistEdge _ _

end Edge

/-- If the apex of a colimit cocone has at least two components, the legs meet each of them. -/
theorem exists_mem_hit {c : (coconeSpace p) _⦋0⦌} (hc : IsColimitCocone c)
    [Nontrivial (π₀ (value (coconeApex c)))] (q₀ : π₀ (value (coconeApex c))) :
    ∃ ε, q₀ ∈ hit c ε := by
  by_contra! hq₀
  obtain ⟨q₁, hq₁⟩ := exists_ne q₀
  obtain ⟨y₁, rfl⟩ := π₀.mk_surjective q₁
  obtain ⟨y₀, rfl⟩ := π₀.mk_surjective q₀
  obtain ⟨E, hE⟩ := exists_edge
    (nerveMap_legs (hq₀) y₁)
  have h := image_eq_of_trivialFibrations (hc c) _ (eq_vertexOf _) E _ hE y₀
  refine hq₁ (Eq.trans ?_ h)
  have e : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) :=
    Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
  change _ = comp _ ((collapse _ _ y₁).app _ ((value (coconeApex c)).map
    (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y₀))
  rw [e, Functor.map_id_apply, collapse_of_eq (comp_vertex y₀), comp_vertex]

/-- The apex of a colimit cocone of a finite diagram of Kan complexes with finitely many
components has finitely many components. -/
theorem finite_π₀_coconeApex [K.Finite] (c : (coconeSpace p) _⦋0⦌)
    (hp : ∀ k, Finite (π₀ (value (p.app _ k)))) (hc : IsColimitCocone c) :
    Finite (π₀ (value (coconeApex c))) := by
  have hS : (⋃ ε, hit c ε).Finite := Set.finite_iUnion (finite_hit c hp)
  by_contra hinf
  have : Infinite (π₀ (value (coconeApex c))) := not_finite_iff_infinite.1 hinf
  obtain ⟨q₀, hq₀⟩ : ∃ q₀, q₀ ∉ ⋃ ε, hit c ε := hS.infinite_compl.nonempty
  exact hq₀ (Set.mem_iUnion.2 (exists_mem_hit hc q₀))

end NerveComponents

end
