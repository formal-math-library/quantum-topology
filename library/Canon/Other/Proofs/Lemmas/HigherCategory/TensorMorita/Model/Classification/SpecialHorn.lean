import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Vertices
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.RestrictionOver

/-!
# Horns with invertible first edge

In a discretely fibrant Segal space, over an invertible edge, restriction from a simplex to the
union of that edge as first edge and some facets containing it is a trivial fibration. Hence in
the quasicategory of vertices horns of index `0` with invertible first edge have fillers.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen SSet.stdSimplex

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc

universe u

namespace Canon.SimplicialSpace

variable {X : SimplicialSpace.{u}} (n : ℕ)

/-- An injective map onto a subcomplex is an isomorphism with it. -/
theorem isIso_lift {K L : SSet.{u}} {A : L.Subcomplex} (f : K ⟶ L) [Mono f]
    (h : SSet.Subcomplex.range f = A) : IsIso (SSet.Subcomplex.lift f h.le) := by
  have : Mono (SSet.Subcomplex.lift f h.le ≫ A.ι) := by
    rw [SSet.Subcomplex.lift_ι]
    infer_instance
  have : Mono (SSet.Subcomplex.lift f h.le) := mono_of_mono _ A.ι
  have : Epi (SSet.Subcomplex.lift f h.le) := by
    have : ∀ d, Epi ((SSet.Subcomplex.lift f h.le).app d) := fun d ↦ by
      refine (epi_iff_surjective _).2 fun ⟨x, hx⟩ ↦ ?_
      obtain ⟨y, hy⟩ := h.ge d hx
      exact ⟨y, Subtype.ext hy⟩
    exact NatTrans.epi_of_epi_app _
  exact isIso_of_mono_of_epi _

/-- The first edge of a simplex. -/
abbrev firstEdge : (⦋1⦌ : SimplexCategory) ⟶ ⦋n + 2⦌ :=
  SimplexCategory.mkOfLe 0 1 (Fin.zero_le _)

/-- The subcomplex of the first edge. -/
abbrev firstEdgeFace : (Δ[n + 2] : SSet.{u}).Subcomplex := face {0, 1}

instance : Mono (firstEdge n) :=
  SimplexCategory.mono_iff_injective.2 fun i j h ↦ by
    revert h
    fin_cases i <;> fin_cases j <;> intro h
    · rfl
    · exact absurd h (by exact (Fin.zero_lt_one : (0 : Fin (n + 3)) < 1).ne)
    · exact absurd h (by exact (Fin.zero_lt_one : (0 : Fin (n + 3)) < 1).ne')
    · rfl

theorem range_firstEdge :
    SSet.Subcomplex.range (SSet.stdSimplex.{u}.map (firstEdge n)) = firstEdgeFace n := by
  rw [range_stdSimplexMap]
  refine congrArg face ?_
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- The first edge of a simplex, onto its face. -/
noncomputable def toFirstEdgeFace : SSet.stdSimplex.{u}.obj ⦋1⦌ ⟶ (firstEdgeFace n : SSet.{u}) :=
  SSet.Subcomplex.lift (SSet.stdSimplex.{u}.map (firstEdge n)) (range_firstEdge n).le

instance : IsIso (toFirstEdgeFace n) := by
  have := mono_stdSimplexMap (firstEdge n)
  exact isIso_lift _ (range_firstEdge n)

/-- The point of the maps out of the first edge given by an edge. -/
noncomputable def edgePoint (f : (Δ[0] : SSet.{u}) ⟶ X _⦋1⦌) :
    (Δ[0] : SSet.{u}) ⟶ mapSpace (discreteSpace (firstEdgeFace n : SSet.{u})) X :=
  f ≫ (evalStd ⦋1⦌ X).inv ≫ mapSpace.precomp (discreteSpaceMap (inv (toFirstEdgeFace n))) X

theorem edgePoint_evalStd (f : (Δ[0] : SSet.{u}) ⟶ X _⦋1⦌) :
    edgePoint n f ≫ mapSpace.precomp (discreteSpaceMap (toFirstEdgeFace n)) X ≫
      (evalStd ⦋1⦌ X).hom = f := by
  simp only [edgePoint, Category.assoc]
  rw [← reassoc_of% mapSpace.precomp_comp, ← Functor.whiskerRight_comp, IsIso.hom_inv_id]
  simp [mapSpace.precomp_id]

variable {n} (hF : X.IsDiscretelyFibrant) (hX : X.IsSegalSpace)
  {f : (Δ[0] : SSet.{u}) ⟶ X _⦋1⦌} (hl : HasLeftInverse f) (hr : HasRightInverse f)

include hF hX hl hr

/-- Over an invertible edge a triangle is restricted equivalently to its first and long edges. -/
theorem restrictsEquivalentlyOver_triangle {t : Fin (n + 3)} (ht : 1 < t) :
    RestrictsEquivalentlyOver (edgePoint n f) (firstEdgeFace n ⊔ face {0, t})
      (face {0, 1, t}) := by
  refine ⟨le_sup_left, sup_le ((face_le_face_iff _ _).2 (by simp))
    ((face_le_face_iff _ _).2 (by simp [Finset.insert_subset_iff])), ?_⟩
  intro P Q i hi
  refine ⟨fun {u v} w ↦ ?_⟩
  let A : (Δ[n + 2] : SSet.{u}).Subcomplex := firstEdgeFace n ⊔ face {0, t}
  let B : (Δ[n + 2] : SSet.{u}).Subcomplex := face {0, 1, t}
  have hAB : A ≤ B := sup_le ((face_le_face_iff _ _).2 (by simp))
    ((face_le_face_iff _ _).2 (by simp [Finset.insert_subset_iff]))
  let φ : (⦋2⦌ : SimplexCategory) ⟶ ⦋n + 2⦌ := SimplexCategory.Hom.mk
    ⟨![0, 1, t], Fin.monotone_iff_le_succ.2 fun j ↦ by
      fin_cases j
      · exact Fin.zero_le _
      · exact ht.le⟩
  have hφ : Mono φ := SimplexCategory.mono_iff_injective.2 (by
    have hm : StrictMono φ.toOrderHom := Fin.strictMono_iff_lt_succ.2 fun j ↦ by
      fin_cases j
      · exact (Fin.zero_lt_one : (0 : Fin (n + 3)) < 1)
      · exact ht
    exact hm.injective)
  have hB : SSet.Subcomplex.range (SSet.stdSimplex.{u}.map φ) = B := by
    rw [range_stdSimplexMap]
    refine congrArg face ?_
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  -- the triangle as a point of the second level
  let Φ : SSet.stdSimplex.{u}.obj ⦋2⦌ ⟶ (B : SSet.{u}) :=
    SSet.Subcomplex.lift (SSet.stdSimplex.{u}.map φ) hB.le
  have : IsIso Φ := by
    have := mono_stdSimplexMap φ
    exact isIso_lift _ hB
  let ψ : (⦋1⦌ : SimplexCategory) ⟶ ⦋n + 2⦌ := SimplexCategory.δ (1 : Fin 3) ≫ φ
  have hψ : SSet.Subcomplex.range (SSet.stdSimplex.{u}.map ψ) =
      (face {0, t} : (Δ[n + 2] : SSet.{u}).Subcomplex) := by
    rw [range_stdSimplexMap]
    refine congrArg face ?_
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  let e₀ : SSet.stdSimplex.{u}.obj ⦋1⦌ ⟶ (A : SSet.{u}) :=
    toFirstEdgeFace n ≫ SSet.Subcomplex.homOfLE le_sup_left
  let e₁ : SSet.stdSimplex.{u}.obj ⦋1⦌ ⟶ (A : SSet.{u}) :=
    SSet.Subcomplex.lift (SSet.stdSimplex.{u}.map ψ) (hψ.le.trans le_sup_right)
  have h₂ : SSet.stdSimplex.{u}.map (SimplexCategory.δ (2 : Fin 3)) ≫ Φ =
      e₀ ≫ SSet.Subcomplex.homOfLE hAB := by
    rw [← cancel_mono B.ι]
    simp only [e₀, Φ, Category.assoc, SSet.Subcomplex.lift_ι, SSet.Subcomplex.homOfLE_ι,
      toFirstEdgeFace]
    refine (SSet.stdSimplex.{u}.map_comp _ _).symm.trans (congrArg (SSet.stdSimplex.{u}.map) ?_)
    refine (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ ?_)))
    fin_cases j <;> rfl
  have h₁ : SSet.stdSimplex.{u}.map (SimplexCategory.δ (1 : Fin 3)) ≫ Φ =
      e₁ ≫ SSet.Subcomplex.homOfLE hAB := by
    rw [← cancel_mono B.ι]
    simp only [e₁, Φ, Category.assoc, SSet.Subcomplex.lift_ι, SSet.Subcomplex.homOfLE_ι]
    rfl
  let S := mapSpace (discreteSpace (B : SSet.{u})) X
  let ev : S ⟶ X _⦋2⦌ := mapSpace.precomp (discreteSpaceMap Φ) X ≫ (evalStd ⦋2⦌ X).hom
  let ed (e : SSet.stdSimplex.{u}.obj ⦋1⦌ ⟶ (A : SSet.{u})) :
      mapSpace (discreteSpace (A : SSet.{u})) X ⟶ X _⦋1⦌ :=
    mapSpace.precomp (discreteSpaceMap e) X ≫ (evalStd ⦋1⦌ X).hom
  have hev : ∀ (j : Fin 3) (e : SSet.stdSimplex.{u}.obj ⦋1⦌ ⟶ (A : SSet.{u})),
      SSet.stdSimplex.{u}.map (SimplexCategory.δ j) ≫ Φ = e ≫ SSet.Subcomplex.homOfLE hAB →
        ev ≫ X.face₂ j = restrictLE X hAB ≫ ed e := fun j e he ↦ by
    change (mapSpace.precomp _ X ≫ (evalStd ⦋2⦌ X).hom) ≫ X.map (SimplexCategory.δ j).op = _
    rw [Category.assoc, ← evalStd_naturality, ← reassoc_of% mapSpace.precomp_comp,
      ← Functor.whiskerRight_comp, he, Functor.whiskerRight_comp, mapSpace.precomp_comp,
      Category.assoc]
  have hv : v ≫ pullback.fst _ _ ≫ ed e₀ = v ≫ pullback.snd _ _ ≫ f := by
    have := pullback.condition (f := restrictLE X (le_sup_left : firstEdgeFace n ≤ A))
      (g := edgePoint n f) =≫
        (mapSpace.precomp (discreteSpaceMap (toFirstEdgeFace n)) X ≫ (evalStd ⦋1⦌ X).hom)
    rw [Category.assoc, Category.assoc, edgePoint_evalStd] at this
    rw [← this]
    simp only [ed, e₀, Category.assoc, Functor.whiskerRight_comp, mapSpace.precomp_comp]
  -- lift against triangles on the invertible first edge
  have := (hF.isStrictSegal hX).rlp_trianglesLong hl hr (x := f ≫ X.face₁ 1) rfl i hi
  have w₁ : u ≫ pullback.fst _ _ ≫ restrictLE X hAB = i ≫ v ≫ pullback.fst _ _ := by
    simpa [restrictOver] using w.w =≫ pullback.fst _ _
  have w₂ : u ≫ pullback.snd _ _ = i ≫ v ≫ pullback.snd _ _ := by
    simpa [restrictOver] using w.w =≫ pullback.snd _ _
  let u' : P ⟶ trianglesOn f := pullback.lift (u ≫ pullback.fst _ _ ≫ ev) (u ≫ pullback.snd _ _)
    (by rw [Category.assoc, Category.assoc, hev 2 e₀ h₂, reassoc_of% w₁, hv,
      ← reassoc_of% w₂, Category.assoc])
  let v' : Q ⟶ X.edgesFrom (f ≫ X.face₁ 1) :=
    pullback.lift (v ≫ pullback.fst _ _ ≫ ed e₁) (v ≫ pullback.snd _ _) (by
      have : ed e₁ ≫ X.face₁ 1 = ed e₀ ≫ X.face₁ 1 := by
        simp only [ed, Category.assoc, show X.face₁ 1 = X.map (SimplexCategory.δ (1 : Fin 2)).op
          from rfl]
        rw [← evalStd_naturality, ← reassoc_of% mapSpace.precomp_comp,
          ← reassoc_of% mapSpace.precomp_comp, ← Functor.whiskerRight_comp,
          ← Functor.whiskerRight_comp]
        congr 3
        rw [← cancel_mono A.ι]
        simp only [e₀, e₁, Category.assoc, SSet.Subcomplex.lift_ι, SSet.Subcomplex.homOfLE_ι,
          toFirstEdgeFace]
        refine (SSet.stdSimplex.{u}.map_comp _ _).symm.trans (Eq.trans ?_
          (SSet.stdSimplex.{u}.map_comp _ _))
        refine congrArg (SSet.stdSimplex.{u}.map) (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
          (funext fun j ↦ ?_)))
        fin_cases j; rfl
      simp only [Category.assoc, this, reassoc_of% hv])
  have sq : CommSq u' i (trianglesLong (f := f) rfl) v' := ⟨pullback.hom_ext
    (by
      simp only [u', v', trianglesLong, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      rw [hev 1 e₁ h₁, reassoc_of% w₁])
    (by simp only [u', v', trianglesLong, Category.assoc, pullback.lift_snd, w₂])⟩
  let l : Q ⟶ S := sq.lift ≫ pullback.fst _ _ ≫ (evalStd ⦋2⦌ X).inv ≫
    mapSpace.precomp (discreteSpaceMap (inv Φ)) X
  have hl₂ : sq.lift ≫ pullback.snd _ _ = v ≫ pullback.snd _ _ := by
    have h := sq.fac_right =≫ pullback.snd _ _
    simp only [v', trianglesLong, Category.assoc, pullback.lift_snd] at h
    exact h
  have hl₁ : sq.lift ≫ pullback.fst _ _ ≫ X.face₂ 1 = v ≫ pullback.fst _ _ ≫ ed e₁ := by
    have h := sq.fac_right =≫ pullback.fst _ _
    simp only [v', trianglesLong, Category.assoc, pullback.lift_fst] at h
    exact h
  have hl₀ : sq.lift ≫ pullback.fst _ _ ≫ X.face₂ 2 = v ≫ pullback.fst _ _ ≫ ed e₀ := by
    rw [pullback.condition, reassoc_of% hl₂, hv]
  have hlev : l ≫ ev = sq.lift ≫ pullback.fst _ _ := by
    simp only [l, ev, Category.assoc]
    rw [← reassoc_of% mapSpace.precomp_comp, ← Functor.whiskerRight_comp, IsIso.hom_inv_id]
    simp [mapSpace.precomp_id]
  have : IsIso ev := by
    have : IsIso (mapSpace.precomp (discreteSpaceMap Φ) X) :=
      ⟨mapSpace.precomp (discreteSpaceMap (inv Φ)) X, by
        rw [← mapSpace.precomp_comp, ← Functor.whiskerRight_comp]; simp [mapSpace.precomp_id], by
        rw [← mapSpace.precomp_comp, ← Functor.whiskerRight_comp]; simp [mapSpace.precomp_id]⟩
    infer_instance
  -- maps out of the two edges are determined by their values
  have hext : ∀ (a b : Q ⟶ mapSpace (discreteSpace (A : SSet.{u})) X),
      a ≫ ed e₀ = b ≫ ed e₀ → a ≫ ed e₁ = b ≫ ed e₁ → a = b := fun a b h₀ h₁ ↦ by
    have bic : SSet.Subcomplex.BicartSq (firstEdgeFace n ⊓ face {0, t}) (firstEdgeFace n)
        (face {0, t}) A := ⟨rfl, rfl⟩
    have pb := mapSpace.isPullback_precomp (isPushout_discreteSpaceMap bic.isPushout) X
    have hK : IsIso (SSet.Subcomplex.lift (SSet.stdSimplex.{u}.map ψ) hψ.le) := by
      have : Mono ψ := inferInstanceAs (Mono (SimplexCategory.δ (1 : Fin 3) ≫ φ))
      have := mono_stdSimplexMap ψ
      exact isIso_lift _ hψ
    have canc : ∀ {T : SSet.{u}} (c : SSet.stdSimplex.{u}.obj ⦋1⦌ ⟶ T) [IsIso c]
        (a b : Q ⟶ mapSpace (discreteSpace T) X),
        a ≫ mapSpace.precomp (discreteSpaceMap c) X ≫ (evalStd ⦋1⦌ X).hom =
          b ≫ mapSpace.precomp (discreteSpaceMap c) X ≫ (evalStd ⦋1⦌ X).hom → a = b := by
      intro T c _ a b h
      have h' := h =≫ ((evalStd ⦋1⦌ X).inv ≫ mapSpace.precomp (discreteSpaceMap (inv c)) X)
      simp only [Category.assoc, Iso.hom_inv_id_assoc] at h'
      rwa [← mapSpace.precomp_comp, ← Functor.whiskerRight_comp, IsIso.inv_hom_id,
        Functor.whiskerRight_id', mapSpace.precomp_id, Category.comp_id, Category.comp_id] at h'
    refine pb.hom_ext (canc (toFirstEdgeFace n) _ _ ?_)
      (canc (SSet.Subcomplex.lift (SSet.stdSimplex.{u}.map ψ) hψ.le) _ _ ?_)
    · simpa [ed, e₀, Functor.whiskerRight_comp, mapSpace.precomp_comp] using h₀
    · have e : e₁ = SSet.Subcomplex.lift (SSet.stdSimplex.{u}.map ψ) hψ.le ≫
          SSet.Subcomplex.homOfLE bic.le₃₄ := by
        rw [← cancel_mono A.ι]
        simp [e₁]
      simpa [ed, e, Functor.whiskerRight_comp, mapSpace.precomp_comp] using h₁
  have hlA : l ≫ restrictLE X hAB = v ≫ pullback.fst _ _ := by
    refine hext _ _ ?_ ?_
    · rw [Category.assoc, ← hev 2 e₀ h₂, reassoc_of% hlev, hl₀, Category.assoc]
    · rw [Category.assoc, ← hev 1 e₁ h₁, reassoc_of% hlev, hl₁, Category.assoc]
  have hlK : l ≫ restrictLE X ((le_sup_left : firstEdgeFace n ≤ A).trans hAB) =
      (v ≫ pullback.snd _ _) ≫ edgePoint n f := by
    rw [← restrictLE_comp le_sup_left hAB, ← Category.assoc, hlA, Category.assoc,
      pullback.condition, Category.assoc]
  refine CommSq.HasLift.mk' ⟨pullback.lift l (v ≫ pullback.snd _ _) hlK, pullback.hom_ext ?_ ?_,
    pullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, pullback.lift_fst, ← cancel_mono ev, Category.assoc, hlev,
      Category.assoc, reassoc_of% sq.fac_left]
    simp [u']
  · rw [Category.assoc, pullback.lift_snd, w₂]
  · simp only [restrictOver, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, hlA]
  · simp only [restrictOver, Category.assoc, pullback.lift_snd]

/-- Over an invertible edge restriction from a face containing the first edge to the union of
that edge and some facets, among them the one opposite the second vertex, not that opposite the
first, is a trivial fibration. -/
theorem restrictsEquivalentlyOver_facets : ∀ (c : ℕ) (T S : Finset (Fin (n + 3))),
    T.card ≤ c → 0 ∈ T → 1 ∈ S → S ⊆ T.erase 0 →
      RestrictsEquivalentlyOver (edgePoint n f)
        (firstEdgeFace n ⊔ S.sup fun j ↦ face (T.erase j)) (face T)
  | 0, T, S, hc, h₀, _, _ => absurd h₀ (by simp [Finset.card_eq_zero.1 (Nat.le_zero.1 hc)])
  | c + 1, T, S, hc, h₀, h₁, hS => by
    induction S using Finset.strongInduction with | _ S ih => ?_
    have h₁T : (1 : Fin (n + 3)) ∈ T := Finset.mem_of_mem_erase (hS h₁)
    have hET : ({0, 1} : Finset (Fin (n + 3))) ⊆ T := by simp [Finset.insert_subset_iff, h₀, h₁T]
    have hle : (firstEdgeFace n ⊔ S.sup fun j ↦ (face (T.erase j) :
        (Δ[n + 2] : SSet.{u}).Subcomplex)) ≤ face T :=
      sup_le ((face_le_face_iff _ _).2 hET)
        (Finset.sup_le fun j _ ↦ (face_le_face_iff _ _).2 (Finset.erase_subset _ _))
    have := kanComplex_point
    by_cases hd : ∃ d ∈ S, d ≠ 1
    · obtain ⟨d, hd, hd₁⟩ := hd
      have hd₀ : d ≠ 0 := Finset.ne_of_mem_erase (hS hd)
      have hdT : d ∈ T := Finset.mem_of_mem_erase (hS hd)
      have h' := ih _ (Finset.erase_ssubset hd) (Finset.mem_erase.2 ⟨hd₁.symm, h₁⟩)
        ((Finset.erase_subset _ _).trans hS)
      have h'' := restrictsEquivalentlyOver_facets c (T.erase d) (S.erase d)
        (by rw [Finset.card_erase_of_mem hdT]; omega) (Finset.mem_erase.2 ⟨hd₀.symm, h₀⟩)
        (Finset.mem_erase.2 ⟨hd₁.symm, h₁⟩) (fun x hx ↦ by
          obtain ⟨hxd, hxS⟩ := Finset.mem_erase.1 hx
          obtain ⟨hx₀, hxT⟩ := Finset.mem_erase.1 (hS hxS)
          simp [hx₀, hxd, hxT])
      have e : firstEdgeFace n ⊔ (S.erase d).sup (fun j ↦ (face ((T.erase d).erase j) :
            (Δ[n + 2] : SSet.{u}).Subcomplex)) =
          (firstEdgeFace n ⊔ (S.erase d).sup fun j ↦ face (T.erase j)) ⊓ face (T.erase d) := by
        rw [subcomplex_sup_inf, Finset.apply_sup_eq_sup_comp (· ⊓ face (T.erase d))
          (fun _ _ ↦ subcomplex_sup_inf _ _ _) (bot_inf_eq _)]
        congr 1
        · exact (inf_eq_left.2 ((face_le_face_iff _ _).2 (by
            simp [Finset.insert_subset_iff, h₀, h₁T, hd₀.symm, hd₁.symm]))).symm
        · refine Finset.sup_congr rfl fun j _ ↦ ?_
          change _ = face (T.erase j) ⊓ _
          rw [face_inter_face]
          congr 1
          ext x
          simp only [Finset.inf_eq_inter, Finset.mem_inter, Finset.mem_erase]
          tauto
      rw [e] at h''
      have e' : (firstEdgeFace n ⊔ (S.erase d).sup fun j ↦ (face (T.erase j) :
          (Δ[n + 2] : SSet.{u}).Subcomplex)) ⊔ face (T.erase d) =
            firstEdgeFace n ⊔ S.sup fun j ↦ face (T.erase j) := by
        conv_rhs => rw [← Finset.insert_erase hd, Finset.sup_insert]
        rw [sup_assoc, sup_comm (face (T.erase d))]
      exact (e' ▸ h''.sup).of_trans_right hF hle h'
    · obtain rfl : S = {1} := Finset.eq_singleton_iff_unique_mem.2
        ⟨h₁, fun x hx ↦ by_contra fun hx' ↦ hd ⟨x, hx, hx'⟩⟩
      rw [Finset.sup_singleton]
      by_cases hm : ∃ m ∈ T, m ≠ 0 ∧ m ≠ 1
      · obtain ⟨t, ht, ht'⟩ := ((T.erase 0).erase 1).exists_min_image id (by
          obtain ⟨m, hm, hm₀, hm₁⟩ := hm
          exact ⟨m, by simp [hm, hm₀, hm₁]⟩)
        obtain ⟨htne₁, htne₀, htT⟩ : t ≠ 1 ∧ t ≠ 0 ∧ t ∈ T := by simpa using ht
        have h01 : ∀ x : Fin (n + 3), x ≠ 0 → x ≠ 1 → 1 < x := fun x hx hx' ↦
          lt_of_le_of_ne (Fin.one_le_of_ne_zero hx) hx'.symm
        have h1t : (1 : Fin (n + 3)) < t := h01 t htne₀ htne₁
        have hmin : ∀ x ∈ T, x ≠ 0 → x ≠ 1 → t ≤ x := fun x hx hx₀ hx₁ ↦
          ht' x (by simp [hx, hx₀, hx₁])
        -- the spines at the third vertex
        have spine : ∀ (U : Finset (Fin (n + 3))), t ∈ U → U ⊆ T →
            X.RestrictsEquivalently (face (U.filter (· ≤ t)) ⊔ face (U.filter (t ≤ ·))) (face U) :=
          fun U htU _ ↦ by
            obtain ⟨h, hh⟩ := innerAnodyne_facets (n := n + 2) _ _ U ∅ le_rfl htU
              (Finset.empty_subset _) rfl
            have e : face (U.filter (· ≤ t)) ⊔ face (U.filter (t ≤ ·)) ⊔
                (∅ : Finset (Fin (n + 3))).sup (fun j ↦ (face (U.erase j) :
                  (Δ[n + 2] : SSet.{u}).Subcomplex)) =
                face (U.filter (· ≤ t)) ⊔ face (U.filter (t ≤ ·)) := by
              rw [Finset.sup_empty, sup_bot_eq]
            exact e ▸ ⟨h, restrictionEquivalences_of_innerAnodyne hF hX hh⟩
        let R : Finset (Fin (n + 3)) := T.filter (t ≤ ·)
        have f₁ : T.filter (· ≤ t) = {0, 1, t} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hx, hxt⟩
            by_contra h
            simp only [not_or] at h
            exact h.2.2 (le_antisymm hxt (hmin x hx h.1 h.2.1))
          · rintro (rfl | rfl | rfl)
            · exact ⟨h₀, Fin.zero_le _⟩
            · exact ⟨h₁T, h1t.le⟩
            · exact ⟨htT, le_rfl⟩
        have f₂ : (T.erase 1).filter (· ≤ t) = {0, t} := by
          rw [Finset.filter_erase, f₁]
          ext x
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hx, h | h | h⟩
            · exact Or.inl h
            · exact absurd h hx
            · exact Or.inr h
          · rintro (rfl | rfl)
            · exact ⟨Fin.zero_ne_one, Or.inl rfl⟩
            · exact ⟨htne₁, Or.inr (Or.inr rfl)⟩
        have f₃ : (T.erase 1).filter (t ≤ ·) = R := by
          rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
          simp [h1t]
        have hU := spine T htT subset_rfl
        rw [f₁] at hU
        have hB := spine (T.erase 1) (Finset.mem_erase.2 ⟨htne₁, htT⟩) (Finset.erase_subset _ _)
        rw [f₂, f₃] at hB
        let B : (Δ[n + 2] : SSet.{u}).Subcomplex := firstEdgeFace n ⊔ face {0, t} ⊔ face R
        have hR : ∀ x ∈ R, x ≠ 0 ∧ x ≠ 1 := fun x hx ↦
          ⟨((Fin.zero_lt_one.trans h1t).trans_le (Finset.mem_filter.1 hx).2).ne',
            (h1t.trans_le (Finset.mem_filter.1 hx).2).ne'⟩
        have e₁ : B ⊓ face (T.erase 1) = face {0, t} ⊔ face R := by
          have hle' : face {0, t} ⊔ face R ≤
              (face (T.erase 1) : (Δ[n + 2] : SSet.{u}).Subcomplex) :=
            sup_le ((face_le_face_iff _ _).2 (by
              simp [Finset.insert_subset_iff, h₀, htT, htne₁]))
              ((face_le_face_iff _ _).2 fun x hx ↦ Finset.mem_erase.2
                ⟨(hR x hx).2, (Finset.mem_filter.1 hx).1⟩)
          rw [show B = firstEdgeFace n ⊔ (face {0, t} ⊔ face R) from sup_assoc _ _ _,
            subcomplex_sup_inf, inf_eq_left.2 hle', face_inter_face, sup_eq_right]
          refine le_trans ?_ le_sup_left
          refine (face_le_face_iff _ _).2 fun x hx ↦ ?_
          simp only [Finset.inf_eq_inter, Finset.mem_inter, Finset.mem_insert,
            Finset.mem_singleton, Finset.mem_erase] at hx
          obtain ⟨rfl | rfl, hx, -⟩ := hx
          · simp
          · exact absurd rfl hx
        have eA : B ⊔ face (T.erase 1) = firstEdgeFace n ⊔ face (T.erase 1) := by
          rw [show B = firstEdgeFace n ⊔ (face {0, t} ⊔ face R) from sup_assoc _ _ _, sup_assoc,
            sup_eq_right.2 (sup_le ((face_le_face_iff _ _).2 (by
              simp [Finset.insert_subset_iff, h₀, htT, htne₁]))
              ((face_le_face_iff _ _).2 fun x hx ↦ Finset.mem_erase.2
                ⟨(hR x hx).2, (Finset.mem_filter.1 hx).1⟩))]
        have hBA : RestrictsEquivalentlyOver (edgePoint n f) B
            (firstEdgeFace n ⊔ face (T.erase 1)) :=
          eA ▸ RestrictsEquivalently.restrictsEquivalentlyOver (le_sup_of_le_left le_sup_left)
            ((e₁.symm ▸ hB).sup)
        have e₂ : B ⊓ face {0, 1, t} =
            (firstEdgeFace n ⊔ face {0, t} : (Δ[n + 2] : SSet.{u}).Subcomplex) := by
          rw [subcomplex_sup_inf, inf_eq_left.2 (sup_le ((face_le_face_iff _ _).2 (by simp))
            ((face_le_face_iff _ _).2 (by simp [Finset.insert_subset_iff]))), face_inter_face,
            sup_eq_left]
          refine le_trans ((face_le_face_iff _ _).2 fun x hx ↦ ?_) le_sup_right
          simp only [Finset.inf_eq_inter, Finset.mem_inter, Finset.mem_insert,
            Finset.mem_singleton] at hx
          obtain ⟨hx, rfl | rfl | rfl⟩ := hx
          · exact absurd rfl (hR _ hx).1
          · exact absurd rfl (hR _ hx).2
          · simp
        have eU : B ⊔ face {0, 1, t} = face {0, 1, t} ⊔ face R := by
          rw [show B = (firstEdgeFace n ⊔ face {0, t}) ⊔ face R from rfl,
            sup_comm _ (face R), sup_assoc, sup_comm (face R),
            sup_eq_right.2 (sup_le ((face_le_face_iff _ _).2 (by simp))
              ((face_le_face_iff _ _).2 (by simp [Finset.insert_subset_iff])))]
        have hBU : RestrictsEquivalentlyOver (edgePoint n f) B (face T) := by
          have := (e₂.symm ▸ restrictsEquivalentlyOver_triangle hF hX hl hr h1t :
            RestrictsEquivalentlyOver (edgePoint n f) (B ⊓ face {0, 1, t}) (face {0, 1, t})).sup
          rw [eU] at this
          exact this.trans (RestrictsEquivalently.restrictsEquivalentlyOver
            (le_sup_of_le_left ((face_le_face_iff _ _).2 (by simp))) hU)
        exact hBA.of_trans_right hF (by simpa using hle) hBU
      · have hT : T = {0, 1} := by
          refine Finset.Subset.antisymm (fun x hx ↦ ?_) hET
          by_contra h
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
          exact hm ⟨x, hx, h.1, h.2⟩
        have e : (firstEdgeFace n ⊔ face (T.erase 1) : (Δ[n + 2] : SSet.{u}).Subcomplex) =
            face T := by
          rw [sup_eq_left.2 ((face_le_face_iff _ _).2 (hT ▸ Finset.erase_subset _ _)), hT]
        rw [e]
        exact RestrictsEquivalently.restrictsEquivalentlyOver ((face_le_face_iff _ _).2 hET)
          ⟨le_rfl, by
            rw [SSet.Subcomplex.homOfLE_refl]
            exact restrictionEquivalences_of_isIso _ _⟩

omit hl hr

/-- In a discretely fibrant Segal space the space of fillers of a horn of index `0` of vertices
whose first edge is an equivalence is contractible. -/
theorem rlp_fillersSpace_horn_zero (σ : (Λ[n + 2, 0] : SSet.{u}) ⟶ X.levelVertices)
    (e : SSet.stdSimplex.{u}.obj ⦋1⦌ ⟶ (Λ[n + 2, 0] : SSet.{u}))
    (he : e ≫ (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι =
      SSet.stdSimplex.{u}.map (firstEdge n))
    (hσ : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (SSet.yonedaEquiv (e ≫ σ)))) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (pullback.snd (mapSpace.precomp
          (discreteSpaceMap (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι) X)
        (SSet.yonedaEquiv.symm (mapPoint σ))) := by
  obtain ⟨hl, hr⟩ := hasInverses_of_isEquivalenceEdge _ hσ
  let e₁₂ : X.levelVertices _⦋1⦌ := SSet.yonedaEquiv (e ≫ σ)
  let f : (Δ[0] : SSet.{u}) ⟶ X _⦋1⦌ := SSet.yonedaEquiv.symm e₁₂
  obtain ⟨hA, h, hh⟩ := restrictsEquivalentlyOver_facets (n := n) hF hX hl hr (n + 3)
    Finset.univ ({0}ᶜ) (by simp) (Finset.mem_univ _) (by simp) (fun x hx ↦ by simpa using hx)
  let A : (Δ[n + 2] : SSet.{u}).Subcomplex :=
    firstEdgeFace n ⊔ ({0}ᶜ : Finset (Fin (n + 3))).sup fun j ↦ face (Finset.univ.erase j)
  have hΛ : A = Λ[n + 2, 0] := by
    rw [SSet.horn_eq_iSup]
    refine le_antisymm (sup_le ?_ (Finset.sup_le fun j hj ↦ ?_)) (iSup_le fun j ↦ ?_)
    · rw [← SSet.horn_eq_iSup, ← range_firstEdge, ← he]
      rintro d _ ⟨x, rfl⟩
      exact (e.app d x).2
    · have hj' : j ∈ ({0}ᶜ : Set (Fin (n + 3))) := fun h ↦
        (Finset.mem_compl.1 hj) (Finset.mem_singleton.2 h)
      refine le_iSup_of_le ⟨j, hj'⟩ (le_of_eq ?_)
      rw [Finset.compl_singleton]
    · have hj : j.1 ∈ ({0}ᶜ : Finset (Fin (n + 3))) :=
        Finset.mem_compl.2 fun h ↦ j.2 (Finset.mem_singleton.1 h)
      refine le_sup_of_le_right (le_trans (le_of_eq ?_) (Finset.le_sup hj))
      rw [Finset.compl_singleton]
  let u : (A : SSet.{u}) ⟶ X.levelVertices := SSet.Subcomplex.homOfLE hΛ.le ≫ σ
  let p : (Δ[0] : SSet.{u}) ⟶ mapSpace (discreteSpace (A : SSet.{u})) X :=
    SSet.yonedaEquiv.symm (mapPoint u)
  have hp : p ≫ restrictLE X hA = edgePoint n f := by
    have : IsIso (mapSpace.precomp (discreteSpaceMap (toFirstEdgeFace n)) X ≫
        (evalStd ⦋1⦌ X).hom) := by
      have : IsIso (mapSpace.precomp (discreteSpaceMap (toFirstEdgeFace n)) X) :=
        ⟨mapSpace.precomp (discreteSpaceMap (inv (toFirstEdgeFace n))) X, by
          rw [← mapSpace.precomp_comp, ← Functor.whiskerRight_comp]; simp [mapSpace.precomp_id],
          by rw [← mapSpace.precomp_comp, ← Functor.whiskerRight_comp]; simp [mapSpace.precomp_id]⟩
      infer_instance
    rw [← cancel_mono (mapSpace.precomp (discreteSpaceMap (toFirstEdgeFace n)) X ≫
      (evalStd ⦋1⦌ X).hom), edgePoint_evalStd]
    have he' : toFirstEdgeFace n ≫ SSet.Subcomplex.homOfLE hA ≫ u = e ≫ σ := by
      simp only [u, ← Category.assoc]
      congr 1
      rw [← cancel_mono (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι, he]
      rfl
    apply SSet.yonedaEquiv.injective
    simp only [p, f, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Category.assoc]
    change (evalStd ⦋1⦌ X).hom.app _
      (mapPoint (toFirstEdgeFace n ≫ SSet.Subcomplex.homOfLE hA ≫ u)) = _
    rw [evalStd_app_mapPoint, he']
  let q : (Δ[0] : SSet.{u}) ⟶ spaceOver (edgePoint n f) hA :=
    pullback.lift p (𝟙 _) (by rw [hp, Category.id_comp])
  have hq : q ≫ pullback.fst _ _ = p := pullback.lift_fst _ _ _
  have sqA := (IsPullback.of_hasPullback (restrictOver (edgePoint n f) hA h) q).paste_horiz
    (isPullback_restrictOver (edgePoint n f) hA h)
  rw [hq] at sqA
  have hrlp : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (pullback.snd (restrictOver (edgePoint n f) hA h) q) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ q) hh
  have : IsIso (face Finset.univ : (Δ[n + 2] : SSet.{u}).Subcomplex).ι := by
    rw [show (face Finset.univ : (Δ[n + 2] : SSet.{u}).Subcomplex) = ⊤ from face_univ _]
    infer_instance
  let restr : ∀ {K L : SSet.{u}} (g : K ⟶ L) [IsIso g],
      mapSpace (discreteSpace L) X ≅ mapSpace (discreteSpace K) X := fun g _ ↦
    { hom := mapSpace.precomp (discreteSpaceMap g) X
      inv := mapSpace.precomp (discreteSpaceMap (inv g)) X
      hom_inv_id := by
        rw [← mapSpace.precomp_comp, ← Functor.whiskerRight_comp]; simp [mapSpace.precomp_id]
      inv_hom_id := by
        rw [← mapSpace.precomp_comp, ← Functor.whiskerRight_comp]; simp [mapSpace.precomp_id] }
  have : IsIso (SSet.Subcomplex.homOfLE hΛ.ge) :=
    ⟨SSet.Subcomplex.homOfLE hΛ.le, rfl, rfl⟩
  have eι : SSet.Subcomplex.homOfLE hΛ.ge ≫ SSet.Subcomplex.homOfLE h ≫
      (face Finset.univ : (Δ[n + 2] : SSet.{u}).Subcomplex).ι =
        (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι := rfl
  have sq : IsPullback ((pullback.fst (restrictOver (edgePoint n f) hA h) q ≫ pullback.fst _ _) ≫
      (restr (face Finset.univ : (Δ[n + 2] : SSet.{u}).Subcomplex).ι).inv)
      (pullback.snd (restrictOver (edgePoint n f) hA h) q)
      (mapSpace.precomp
        (discreteSpaceMap (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι) X)
      (SSet.yonedaEquiv.symm (mapPoint σ)) := by
    refine sqA.of_iso (Iso.refl _) (restr _).symm (Iso.refl _)
      (restr (SSet.Subcomplex.homOfLE hΛ.ge)) (Category.id_comp _).symm (by simp) ?_ ?_
    · simp only [restr, Iso.symm_hom, restrictLE]
      simp only [← mapSpace.precomp_comp, ← Functor.whiskerRight_comp]
      congr 2
      rw [← eι]
      simp
    · refine SSet.yonedaEquiv.injective ?_
      simp only [p, restr, Iso.refl_hom, Category.id_comp, SSet.yonedaEquiv_comp,
        Equiv.apply_symm_apply]
      rw [precomp_mapPoint]
      refine congrArg mapPoint ?_
      rw [show u = SSet.Subcomplex.homOfLE hΛ.le ≫ σ from rfl, ← Category.assoc,
        SSet.Subcomplex.homOfLE_comp, SSet.Subcomplex.homOfLE_refl, Category.id_comp]
  exact ((MorphismProperty.monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
    (Arrow.isoMk sq.isoPullback (Iso.refl _))).1 hrlp

/-- In the vertices of a discretely fibrant Segal space horns of index `0` whose first edge is
an equivalence have fillers. -/
theorem exists_filler_horn_zero (σ : (Λ[n + 2, 0] : SSet.{u}) ⟶ X.levelVertices)
    (e : SSet.stdSimplex.{u}.obj ⦋1⦌ ⟶ (Λ[n + 2, 0] : SSet.{u}))
    (he : e ≫ (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι =
      SSet.stdSimplex.{u}.map (firstEdge n))
    (hσ : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (SSet.yonedaEquiv (e ≫ σ)))) :
    ∃ τ : (Δ[n + 2] : SSet.{u}) ⟶ X.levelVertices,
      (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι ≫ τ = σ := by
  have := rlp_fillersSpace_horn_zero hF hX σ e he hσ (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
    (inferInstanceAs (Mono _))
  have sq : CommSq (SSet.Subcomplex.isInitialBot.to _) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
      (pullback.snd (mapSpace.precomp
          (discreteSpaceMap (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι) X)
        (SSet.yonedaEquiv.symm (mapPoint σ))) (𝟙 _) :=
    ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  obtain ⟨τ, hτ⟩ := mapPoint_bijective.2 (SSet.yonedaEquiv (sq.lift ≫ pullback.fst _ _))
  refine ⟨τ, mapPoint_bijective.1 ?_⟩
  rw [← precomp_mapPoint, hτ, ← SSet.yonedaEquiv_comp, Category.assoc, pullback.condition,
    sq.fac_right_assoc, Category.id_comp, Equiv.apply_symm_apply]

end Canon.SimplicialSpace
