import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.CapBirth
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.PointTransfer
import Canon.Other.Proofs.Lemmas.LinkHomology.MovieStack
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Movie

/-!
# Disoriented maps of stacked movies and of the movie at rest

Retiming a movie keeps its disoriented maps and appending movies composes them. Hence movies of
two collared cobordisms give a movie of their stack with the composite map, and the product
cobordism has a movie whose only map is the identity.

## Main results

* `Canon.LinkHomology.Movie.exists_movie_stack_disoriented`;
* `Canon.LinkHomology.Movie.exists_movie_product_disoriented`.
-/

noncomputable section

open CategoryTheory

namespace Canon

open LinkCobordism ClarkMorrisonWalker

namespace LinkHomology

variable {R : Type} [CommRing R] {ω : Rˣ}

namespace Movie

variable {L₀ L₁ M₀ M₁ L L' : Link} {T : LinkCobordism L₀ L₁} {T' : LinkCobordism M₀ M₁}
  {a α β : ℝ} {D D' : LinkDiagram} {V : D.Drawing L} {V' : D'.Drawing L'}

/-- Moving a movie in time leaves its disoriented chain maps as they are. -/
theorem isDisorientedMovieMap_retime_iff : ∀ {D' : LinkDiagram} {L' : Link}
    {b : ℝ} {V' : D'.Drawing L'} (m : Movie T a V b V') (h : AgreesRetimed T T' a b α β)
    (hD : IsSquareZero R ω D) (hD' : IsSquareZero R ω D')
    (φ : disorientedComplex D hD ⟶ disorientedComplex D' hD'),
    (m.retime T' α β h).IsDisorientedMovieMap R ω hD hD' φ ↔
      m.IsDisorientedMovieMap R ω hD hD' φ
  | _, _, _, _, .nil _, _, _, _, _ => by simp only [retime, IsDisorientedMovieMap]
  | _, _, _, _, .cons init step lt hs hw, h, hD, hD', φ => by
    simp only [retime, IsDisorientedMovieMap]
    exact exists_congr fun hE => exists_congr fun ψ => exists_congr fun χ =>
      and_congr (isDisorientedMovieMap_retime_iff init (h.mono le_rfl lt.le) hD hE ψ) Iff.rfl

/-- The disoriented chain maps of two movies compose. -/
theorem isDisorientedMovieMap_append_iff {b : ℝ}
    (m : Movie T a V b V') : ∀ {D'' : LinkDiagram} {L'' : Link} {c : ℝ} {W : D''.Drawing L''}
    (m' : Movie T b V' c W) (hD : IsSquareZero R ω D) (hD'' : IsSquareZero R ω D'')
    (φ : disorientedComplex D hD ⟶ disorientedComplex D'' hD''),
    (m.append m').IsDisorientedMovieMap R ω hD hD'' φ ↔
      ∃ (hD' : IsSquareZero R ω D') (ψ : _) (χ : _),
        m.IsDisorientedMovieMap R ω hD hD' ψ ∧ m'.IsDisorientedMovieMap R ω hD' hD'' χ ∧
          φ = ψ ≫ χ
  | _, _, _, _, .nil _, hD, hD'', φ => by
    simp only [append, IsDisorientedMovieMap]
    exact ⟨fun h => ⟨hD'', φ, _, h, rfl, (Category.comp_id φ).symm⟩,
      fun ⟨_, ψ, _, hψ, e, h⟩ => by rw [h, e, Category.comp_id]; exact hψ⟩
  | _, _, _, _, .cons init step lt hs hw, hD, hD'', φ => by
    simp only [append, IsDisorientedMovieMap]
    constructor
    · rintro ⟨hE, ψ₁, χ, hψ₁, hχ, rfl⟩
      obtain ⟨hD', ψ, ψ', hψ, hψ', rfl⟩ :=
        (isDisorientedMovieMap_append_iff m init hD hE ψ₁).1 hψ₁
      exact ⟨hD', ψ, ψ' ≫ χ, hψ, ⟨hE, ψ', χ, hψ', hχ, rfl⟩, Category.assoc ψ ψ' χ⟩
    · rintro ⟨hD', ψ, _, hψ, ⟨hE, ψ', χ, hψ', hχ, rfl⟩, rfl⟩
      exact ⟨hE, ψ ≫ ψ', χ,
        (isDisorientedMovieMap_append_iff m init hD hE _).2 ⟨hD', ψ, ψ', hψ, hψ', rfl⟩,
        hχ, (Category.assoc ψ ψ' χ).symm⟩

/-- Movies of two collared cobordisms make a movie of their stack whose disoriented map is the
composite. -/
theorem exists_movie_stack_disoriented {L₀ L₁ L₂ : Link} {S : LinkCobordism L₀ L₁}
    {T : LinkCobordism L₁ L₂} {D₀ D₁ D₂ : LinkDiagram} {V₀ : D₀.Drawing L₀}
    {V₁ : D₁.Drawing L₁} {V₂ : D₂.Drawing L₂} {h₀ : IsSquareZero R ω D₀}
    {h₁ : IsSquareZero R ω D₁} {h₂ : IsSquareZero R ω D₂}
    (hS : S.IsCollared) (hT : T.IsCollared) (J : Movie S 0 V₀ 1 V₁) (J' : Movie T 0 V₁ 1 V₂)
    {ψ : disorientedComplex D₀ h₀ ⟶ disorientedComplex D₁ h₁}
    {χ : disorientedComplex D₁ h₁ ⟶ disorientedComplex D₂ h₂}
    (hψ : J.IsDisorientedMovieMap R ω h₀ h₁ ψ) (hχ : J'.IsDisorientedMovieMap R ω h₁ h₂ χ) :
    ∃ M : Movie (stack S T hS hT) 0 V₀ 1 V₂,
      M.IsDisorientedMovieMap R ω h₀ h₂ (ψ ≫ χ) := by
  have key : ∀ a m m' b : ℝ, a = 0 → b = 1 → m' = m →
      ∀ (A : Movie (stack S T hS hT) a V₀ m V₁) (B : Movie (stack S T hS hT) m' V₁ b V₂),
        A.IsDisorientedMovieMap R ω h₀ h₁ ψ → B.IsDisorientedMovieMap R ω h₁ h₂ χ →
          ∃ M : Movie (stack S T hS hT) 0 V₀ 1 V₂,
            M.IsDisorientedMovieMap R ω h₀ h₂ (ψ ≫ χ) := by
    rintro a m m' b rfl rfl rfl A B hA hB
    exact ⟨A.append B,
      (isDisorientedMovieMap_append_iff A B h₀ h₂ _).2 ⟨h₁, ψ, χ, hA, hB, rfl⟩⟩
  exact key _ _ _ _ (by norm_num) (by norm_num) (by norm_num) _ _
    ((isDisorientedMovieMap_retime_iff J (agreesRetimed_stack_lower hS hT) h₀ h₁ ψ).2 hψ)
    ((isDisorientedMovieMap_retime_iff J' (agreesRetimed_stack_upper hS hT) h₁ h₂ χ).2 hχ)

end Movie

/-- The disoriented map of a relabelling by the identity is the identity. -/
theorem eq_id_of_isDisorientedStepMap_relabel {D : LinkDiagram} {hD : IsSquareZero R ω D}
    (M : D.Relabelling D) (hc : M.crossing = Equiv.refl _) (hk : M.circle = Equiv.refl _)
    {φ : disorientedComplex D hD ⟶ disorientedComplex D hD}
    (h : (MovieStep.relabel M).IsDisorientedStepMap φ) : φ = 𝟙 _ := by
  have hp : alongMap M.point = samePoint D := by
    funext p q
    have hp : ∀ x, M.point x = x := fun x => by
      rcases x with ⟨c, s⟩ | i <;> simp [LinkDiagram.Relabelling.point, hc, hk]
    simp only [alongMap, samePoint, hp]
  ext r : 1
  refine Mat_.hom_ext _ _ fun (B : StateLayer D r) (B' : StateLayer D r) => ?_
  rw [HomologicalComplex.id_f]
  have hB := h B.1 B'.1
  have hh : stateHeight D B'.1 = stateHeight D B.1 := B'.2.trans B.2.symm
  rw [mapEntry] at hB
  replace hB := (dif_pos hh).symm.trans hB
  obtain ⟨B, rfl⟩ := B
  refine hB.trans ?_
  rw [MovieStep.disorientedRelabelEntry]
  by_cases hB' : (⟨B, rfl⟩ : StateLayer D (stateHeight D B)) = B'
  · subst hB'
    refine Eq.trans ?_ (Mat_.id_apply_self ((disorientedComplex D hD).X _) _).symm
    rw [if_pos (show B = B.image M.crossing by simp [hc]), hp, MovieStep.relabelSign]
    have h0 : inversionsOn M.crossing (Finset.univ.filter (IsDisorientedAt D B)) = 0 := by
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => if_neg fun hxy => ?_
      simp only [hc, Equiv.refl_apply] at hxy
      exact hxy.2.asymm hxy.1
    rw [h0, pow_zero, Int.cast_one, one_smul]
    have key : ∀ σ, σ = Equiv.refl _ →
        stateHom R ω (isSeamPairing_crossingMate σ B B) (samePoint D) = 𝟙 _ := by
      rintro _ rfl
      exact stateHom_crossingMate_refl D B
    exact key _ hc
  · exact (if_neg fun e => hB' (Subtype.ext ((show B'.1 = B from
      e.trans (by simp [hc])).symm))).trans (Mat_.id_apply_of_ne
      ((disorientedComplex D hD).X _) _ _ hB').symm

/-- The product cobordism has a movie whose only disoriented map is the identity. -/
theorem Movie.exists_movie_product_disoriented {D : LinkDiagram} {L : Link} (V : D.Drawing L) :
    ∃ J : Movie (LinkCobordism.product L) 0 V 1 V,
      ∀ (hD : IsSquareZero R ω D) φ, J.IsDisorientedMovieMap R ω hD hD φ → φ = 𝟙 _ := by
  let M : D.Relabelling D := ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl, fun x => by simp⟩
  refine ⟨(Movie.nil V).cons (.relabel M) zero_lt_one (isSliceAt_product L ⟨zero_le_one, le_rfl⟩)
    (isPlanarIsotopyPiece_of_forall_isSliceAt zero_le_one (fun _ hτ => isSliceAt_product L hτ)
      (fun _ => rfl) fun _ => rfl),
    fun hD φ h => ?_⟩
  exact eq_id_of_isDisorientedStepMap_relabel M rfl rfl
    ((CapBirth.movieMap_single (.relabel M) _ _ _).1 h)

end LinkHomology

end Canon
