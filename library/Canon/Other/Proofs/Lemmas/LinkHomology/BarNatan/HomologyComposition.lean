import Canon.Other.Proofs.Knot.Cobordism.Category
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.HomologyUpToSign
import Canon.Other.Proofs.Lemmas.LinkHomology.MovieHalves

/-!
# Cylinders and composites on Khovanov homology

Every cobordism between drawn links has a representation. Once formal maps are invariant up to
homotopy and sign, a representation of a cobordism isotopic to a cylinder gives the identity up to
sign, and one of a cobordism isotopic to a stack gives the composite of the maps of its factors up
to sign.

## Main results

* `LinkHomology.nonempty_representation`;
* `LinkHomology.exists_sign_homologyMap_cylinder`,
  `LinkHomology.exists_sign_homologyMap_composite`,
  `LinkHomology.khovanovHomology_functorial_of_formalMaps`.
-/

noncomputable section

open Set CategoryTheory

namespace Canon

open LinkHomology LinkCobordism

variable {R : Type*} [CommRing R] {L₀ L₁ L₂ : Link} {D D₀ D₁ D₂ : LinkDiagram}

/-- A relabelling that matches a drawing with itself fixes every chain. -/
theorem LinkDiagram.Drawing.relabelChains_eq_self {L : Link} {V : D.Drawing L}
    {e : D.Relabelling D} (he : V.IsMatched V e.crossing e.circle)
    (v : KhovanovGenerator D.toUnorientedDiagram → R) : relabelChains R e v = v := by
  have hc : e.crossing = Equiv.refl _ := Equiv.ext fun c =>
    congrArg Prod.fst (V.injective (he.1 c true))
  have hk : e.circle = Equiv.refl _ := Equiv.ext fun k =>
    V.freeCircle.injective (Subtype.ext (he.2 k))
  obtain ⟨φ, hφ⟩ := exists_isFormalStepMap_relabel ℤ V.isPlanar_ofLinkDiagram
    V.isPlanar_ofLinkDiagram e
  rw [← MovieStep.formalChains_relabel (R := R) e hφ,
    eq_id_of_isFormalStepMap_relabel e hc hk hφ, formalChains_id, LinearMap.id_apply]

/-- On the drawings of its own ends a representation takes the class of a cycle to that of its
image by any chain map of the movie. -/
theorem LinkCobordism.Representation.IsHomologyMap.exists_mk_eq {S : LinkCobordism L₀ L₁}
    {J : S.Representation} {θ : _} (h : J.IsHomologyMap R J.firstDrawing J.lastDrawing θ)
    {μ : _} (hμ : J.movie.IsMovieMap R μ) (i j : ℤ) (v : khovanovCycles R J.first i j) :
    ∃ w : khovanovCycles R J.last i (j + eulerCharacteristic S.carrier),
      w.1 = μ v.1 ∧ θ i j (Submodule.Quotient.mk v) = Submodule.Quotient.mk w := by
  obtain ⟨e₀, e₁, φ, he₀, he₁, hφ, h⟩ := h
  obtain ⟨w, hw, hθ⟩ := h i j v
  rw [LinkDiagram.Drawing.relabelChains_eq_self he₀,
    LinkDiagram.Drawing.relabelChains_eq_self he₁] at hw
  refine ⟨⟨μ v.1, (J.isKhovanovChainMap_of_isMovieMap hμ).mem_cycles v.2⟩, rfl, hθ.trans ?_⟩
  rw [Submodule.Quotient.eq, Submodule.mem_comap, map_sub]
  have hb := hφ.sub_mem_boundaries hμ v.2
  rw [J.degree_eq_eulerCharacteristic, ← hw] at hb
  exact hb

namespace LinkHomology

/-- Every cobordism between drawn links has a representation. -/
theorem nonempty_representation (S : LinkCobordism L₀ L₁) (V₀ : D₀.Drawing L₀)
    (V₁ : D₁.Drawing L₁) : Nonempty S.Representation :=
  let ⟨_, h, ⟨K⟩⟩ := S.exists_isotopic_movie V₀ V₁
  ⟨⟨_, h, _, _, V₀, V₁, K⟩⟩

/-- The product of a drawn link has a movie with the identity as chain map. -/
theorem exists_movie_product_maps (R : Type*) [CommRing R] {L : Link} (V : D.Drawing L) :
    ∃ K : Movie (LinkCobordism.product L) 0 V 1 V, K.degree = 0 ∧ K.IsMovieMap R LinearMap.id := by
  let I : D.Relabelling D := ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl, fun x => by simp⟩
  refine ⟨(Movie.nil V).cons (.relabel I) zero_lt_one (isSliceAt_product L ⟨zero_le_one, le_rfl⟩)
    (isPlanarIsotopyPiece_of_forall_isSliceAt zero_le_one (fun _ hτ => isSliceAt_product L hτ)
      (fun _ => rfl) fun _ => rfl), Movie.degree_single _ _ _ _,
    (Movie.isMovieMap_single_iff (.relabel I) _ _ _ _).2 ?_⟩
  exact LinearMap.ext fun v =>
    (LinkDiagram.Drawing.relabelChains_eq_self (V := V) ⟨fun _ _ => rfl, fun _ => rfl⟩ v).symm

variable (hmap : FormalMapsExist) (hiso : FormalMapsInvariant)
include hmap hiso

/-- A representation of a cobordism isotopic to a cylinder gives the identity up to sign. -/
theorem exists_sign_homologyMap_cylinder {L : Link} {S : LinkCobordism L L}
    (hS : S.IsIsotopicRelBoundary (LinkCobordism.product L))
    (V : D.Drawing L) (J : S.Representation) {θ : _} (hθ : J.IsHomologyMap R V V θ) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ (i j : ℤ) (v : khovanovCycles R D i j),
      ∃ w : khovanovCycles R D i (j + eulerCharacteristic S.carrier),
        w.1 = (ε : R) • v.1 ∧ θ i j (Submodule.Quotient.mk v) = Submodule.Quotient.mk w := by
  obtain ⟨K, -, hK⟩ := exists_movie_product_maps R V
  let Q : S.Representation := ⟨_, hS, D, D, V, V, K⟩
  obtain ⟨-, -, -, η, hη⟩ := Q.exists_maps (R := R) (V₀ := V) (V₁ := V)
  obtain ⟨ε, hε, h⟩ := exists_sign_homologyMap hmap hiso V V Q J hη hθ
  refine ⟨ε, hε, fun i j v => ?_⟩
  obtain ⟨w, hw, hηv⟩ := hη.exists_mk_eq hK i j v
  refine ⟨(ε : R) • w, ?_, ?_⟩
  · rw [Submodule.coe_smul, hw, LinearMap.id_apply]
  · rw [h, LinearMap.smul_apply, hηv, Submodule.Quotient.mk_smul]

/-- A representation of a cobordism isotopic to one with two given halves gives the composite of
the maps of the halves up to sign. -/
theorem exists_sign_homologyMap_composite {S : LinkCobordism L₀ L₁} {S' : LinkCobordism L₁ L₂}
    {T T₁ : LinkCobordism L₀ L₂} (hT : T.IsIsotopicRelBoundary T₁) (hhalves : T₁.HasHalves S S')
    {V₀ : D₀.Drawing L₀} {V₁ : D₁.Drawing L₁} {V₂ : D₂.Drawing L₂} (J : S.Representation)
    (J' : S'.Representation) (K : T.Representation) {θ θ' η : _} (hθ : J.IsHomologyMap R V₀ V₁ θ)
    (hθ' : J'.IsHomologyMap R V₁ V₂ θ') (hη : K.IsHomologyMap R V₀ V₂ η) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ (i j : ℤ) (v : khovanovCycles R D₀ i j)
        (w : khovanovCycles R D₁ i (j + eulerCharacteristic S.carrier))
        (u : khovanovCycles R D₂ i
          (j + eulerCharacteristic S.carrier + eulerCharacteristic S'.carrier)),
        θ i j (Submodule.Quotient.mk v) = Submodule.Quotient.mk w →
          θ' i _ (Submodule.Quotient.mk w) = Submodule.Quotient.mk u →
          ∃ u' : khovanovCycles R D₂ i (j + eulerCharacteristic T.carrier),
            u'.1 = (ε : R) • u.1 ∧
              η i j (Submodule.Quotient.mk v) = Submodule.Quotient.mk u' := by
  obtain ⟨S₂, hS₂, hin⟩ := S.exists_movie_isotopicRelCollars
    (IsSliceAt.isGenericOver_of_drawing S.slice_zero V₀)
    (IsSliceAt.isGenericOver_of_drawing S.slice_one V₁)
  obtain ⟨S₂', hS₂', hin'⟩ := S'.exists_movie_isotopicRelCollars
    (IsSliceAt.isGenericOver_of_drawing S'.slice_zero V₁)
    (IsSliceAt.isGenericOver_of_drawing S'.slice_one V₂)
  obtain ⟨T', hT', hhalves'⟩ := hhalves.exists_isotopic hS₂ hS₂'
  obtain ⟨K₁⟩ := hin.nonempty_movie V₀ V₁
  obtain ⟨K₂⟩ := hin'.nonempty_movie V₁ V₂
  obtain ⟨μ₁, hμ₁⟩ := K₁.exists_isMovieMap R
  obtain ⟨μ₂, hμ₂⟩ := K₂.exists_isMovieMap R
  obtain ⟨M, hMd, hM⟩ := exists_movie_halves hhalves' K₁ K₂ hμ₁ hμ₂
  let Q : T.Representation := ⟨_, hT.trans hT', _, _, V₀, V₂, M⟩
  let Q₁ : S.Representation := ⟨_, hS₂.isIsotopicRelBoundary, _, _, _, _, K₁⟩
  let Q₂ : S'.Representation := ⟨_, hS₂'.isIsotopicRelBoundary, _, _, _, _, K₂⟩
  have hχ : eulerCharacteristic T.carrier =
      eulerCharacteristic S.carrier + eulerCharacteristic S'.carrier := by
    rw [← Q.degree_eq_eulerCharacteristic, ← Q₁.degree_eq_eulerCharacteristic,
      ← Q₂.degree_eq_eulerCharacteristic]
    exact hMd
  obtain ⟨-, -, -, ζ, hζ⟩ := Q.exists_maps (R := R) (V₀ := V₀) (V₁ := V₂)
  obtain ⟨-, -, -, ζ₁, hζ₁⟩ := Q₁.exists_maps (R := R) (V₀ := V₀) (V₁ := V₁)
  obtain ⟨-, -, -, ζ₂, hζ₂⟩ := Q₂.exists_maps (R := R) (V₀ := V₁) (V₁ := V₂)
  obtain ⟨c, hc, h⟩ := exists_sign_homologyMap hmap hiso V₀ V₂ Q K hζ hη
  obtain ⟨a, ha, h₁⟩ := exists_sign_homologyMap hmap hiso V₀ V₁ Q₁ J hζ₁ hθ
  obtain ⟨b, hb, h₂⟩ := exists_sign_homologyMap hmap hiso V₁ V₂ Q₂ J' hζ₂ hθ'
  refine ⟨c * (b * a), by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> simp, fun i j v w u hw hu => ?_⟩
  obtain ⟨w₀, hw₀, hζv⟩ := hζ.exists_mk_eq hM i j v
  obtain ⟨u₁, hu₁, hζ₁v⟩ := hζ₁.exists_mk_eq hμ₁ i j v
  obtain ⟨z, hz, hζ₂u⟩ := hζ₂.exists_mk_eq hμ₂ i (j + eulerCharacteristic S.carrier) u₁
  have hu' : (Submodule.Quotient.mk (((b * a : ℤ) : R) • z) : khovanovHomology R D₂ i
      (j + eulerCharacteristic S.carrier + eulerCharacteristic S'.carrier)) =
        Submodule.Quotient.mk u := by
    rw [← hu, ← hw, h₁, LinearMap.smul_apply, hζ₁v, h₂, LinearMap.smul_apply, map_smul, hζ₂u,
      Submodule.Quotient.mk_smul, smul_smul, Int.cast_mul]
  rw [Submodule.Quotient.eq, Submodule.mem_comap, map_sub] at hu'
  have hmem : ((c * (b * a) : ℤ) : R) • u.1 ∈
      khovanovCycles R D₂ i (j + eulerCharacteristic T.carrier) := by
    rw [hχ, ← add_assoc]
    exact Submodule.smul_mem _ _ u.2
  refine ⟨⟨_, hmem⟩, rfl, ?_⟩
  rw [h, LinearMap.smul_apply, hζv, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
    Submodule.mem_comap, map_sub]
  show (c : R) • w₀.1 - ((c * (b * a) : ℤ) : R) • u.1 ∈
    khovanovBoundaries R D₂ i (j + eulerCharacteristic T.carrier)
  have hba : ((b * a : ℤ) : R) * ((b * a : ℤ) : R) = 1 := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
  have hmul := Submodule.smul_mem _ ((c : R) * ((b * a : ℤ) : R)) hu'
  simp only [Submodule.subtype_apply, Submodule.coe_smul, smul_sub, smul_smul, mul_assoc, hba,
    mul_one] at hmul
  rw [hw₀, LinearMap.comp_apply, ← hu₁, ← hz, Int.cast_mul c, hχ, ← add_assoc]
  exact hmul

/-- Khovanov homology is a functor up to sign, once formal maps are invariant up to homotopy and
sign. -/
theorem khovanovHomology_functorial_of_formalMaps (R : Type*) [CommRing R] :
    (∀ (L₀ L₁ : Link) (S : LinkCobordism L₀ L₁) (D₀ D₁ : LinkDiagram) (V₀ : D₀.Drawing L₀)
        (V₁ : D₁.Drawing L₁),
      Nonempty S.Representation ∧
      (∀ J : S.Representation,
        J.movie.degree = eulerCharacteristic S.carrier ∧
        (∃ φ, J.movie.IsMovieMap R φ) ∧
        (∀ φ, J.movie.IsMovieMap R φ →
          IsKhovanovChainMap R J.first J.last (eulerCharacteristic S.carrier) φ) ∧
        ∃ θ, J.IsHomologyMap R V₀ V₁ θ) ∧
      ∀ (J J' : S.Representation) θ θ',
        J.IsHomologyMap R V₀ V₁ θ → J'.IsHomologyMap R V₀ V₁ θ' →
          ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ i j : ℤ, θ' i j = (ε : R) • θ i j) ∧
    (∀ (L : Link) (S : CollaredCobordism L L), S.toHom = 𝟙 L →
      ∀ (D : LinkDiagram) (V : D.Drawing L) (J : S.toLinkCobordism.Representation) θ,
        J.IsHomologyMap R V V θ →
          ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ (i j : ℤ) (v : khovanovCycles R D i j),
            ∃ w : khovanovCycles R D i (j + eulerCharacteristic S.carrier),
              w.1 = (ε : R) • v.1 ∧
                θ i j (Submodule.Quotient.mk v) = Submodule.Quotient.mk w) ∧
    ∀ (L₀ L₁ L₂ : Link) (S : CollaredCobordism L₀ L₁) (S' : CollaredCobordism L₁ L₂)
      (T : CollaredCobordism L₀ L₂), S.toHom ≫ S'.toHom = T.toHom →
      ∀ (D₀ D₁ D₂ : LinkDiagram) (V₀ : D₀.Drawing L₀) (V₁ : D₁.Drawing L₁)
        (V₂ : D₂.Drawing L₂) (J : S.toLinkCobordism.Representation)
        (J' : S'.toLinkCobordism.Representation) (K : T.toLinkCobordism.Representation) θ θ' η,
        J.IsHomologyMap R V₀ V₁ θ → J'.IsHomologyMap R V₁ V₂ θ' →
          K.IsHomologyMap R V₀ V₂ η →
          ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
            ∀ (i j : ℤ) (v : khovanovCycles R D₀ i j)
              (w : khovanovCycles R D₁ i (j + eulerCharacteristic S.carrier))
              (u : khovanovCycles R D₂ i
                (j + eulerCharacteristic S.carrier + eulerCharacteristic S'.carrier)),
              θ i j (Submodule.Quotient.mk v) = Submodule.Quotient.mk w →
                θ' i _ (Submodule.Quotient.mk w) = Submodule.Quotient.mk u →
                ∃ u' : khovanovCycles R D₂ i (j + eulerCharacteristic T.carrier),
                  u'.1 = (ε : R) • u.1 ∧
                    η i j (Submodule.Quotient.mk v) = Submodule.Quotient.mk u' :=
  ⟨fun _ _ S _ _ V₀ V₁ => ⟨nonempty_representation S V₀ V₁, fun J => J.exists_maps,
      fun J J' _ _ => exists_sign_homologyMap hmap hiso V₀ V₁ J J'⟩,
    fun _ _ hS _ V J _ => exists_sign_homologyMap_cylinder hmap hiso
      (IsIsotopicRelCollars.isIsotopicRelBoundary (Quotient.exact hS)) V J,
    fun _ _ _ S S' _ hT _ _ _ _ _ _ J J' K _ _ _ => exists_sign_homologyMap_composite hmap hiso
      (IsIsotopicRelCollars.isIsotopicRelBoundary (Quotient.exact hT)).symm
      (hasHalves_stack S.isCollared S'.isCollared) J J' K⟩

end LinkHomology

end Canon

end
