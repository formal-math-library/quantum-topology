import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.MovedFraming
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TangentFields

/-!
# Moving families of bordisms with fields

A move of the ambient space mapping the grid of a family to another grid carries the family, and by
its derivative the fields on it, to a family over the new grid. This commutes with reindexing.

## Main definitions

* `Canon.Bordism.BordismFamily.move`: the moved family.
* `Canon.Bordism.StructuredFamily.move`: the moved family with the moved field.
-/

open CategoryTheory Set

namespace Canon.Bordism

variable {n m l : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory}

namespace AmbientMove

variable (F : AmbientMove n l)

/-- The derivative of a move maps vertical tangent spaces into those of the image. -/
theorem map_verticalTangent_le (M : Set (Point n l)) (p : Point n l) :
    (verticalTangent M p).map (F.tangentMap p) ≤ verticalTangent (F.apply '' M) (F.apply p) :=
  Submodule.map_le_iff_le_comap.2
    (Submodule.span_le.2 fun _ hv ↦ Submodule.subset_span (mapsTo_tangent hv))

variable {F} {I J : IntervalGrid k l}

/-- The inverse of a move is continuous on a finite union of moved families. -/
theorem MapsGrid.continuous_of_comp_iUnion {ι : Type*} [Finite ι] (h : F.MapsGrid I J)
    {M : ι → Set (Point n l)} (hM : ∀ β, IsBordismFamily I (M β))
    {g : F.apply '' (⋃ β, M β) → Point n l}
    (hg : ∀ y, g y ∈ (⋃ β, M β) ∧ F.apply (g y) = y.1) : Continuous g := by
  refine (locallyFinite_of_finite fun β ↦
    {y : F.apply '' (⋃ β, M β) | y.1 ∈ F.apply '' M β}).continuous
      (iUnion_eq_univ_iff.2 fun y ↦ ?_) (fun β ↦ ?_) fun β ↦ ?_
  · obtain ⟨β, hβ⟩ := mem_iUnion.1 (hg y).1
    exact ⟨β, _, hβ, (hg y).2⟩
  · refine isClosed_of_closure_subset fun y hy ↦ (h.isBordismFamily (hM β)).isClosed y.1
      (map_mem_closure continuous_subtype_val hy fun x hx ↦ hx) ?_
    obtain ⟨γ, hγ⟩ := mem_iUnion.1 (hg y).1
    rw [← (hg y).2]
    exact (h.mem_box_iff _).2 ((hM γ).mem_box _ hγ)
  · let g' : F.apply '' M β → Point n l := fun z ↦
      g ⟨z.1, image_mono (subset_iUnion M β) z.2⟩
    have hg' : ∀ z, g' z ∈ M β ∧ F.apply (g' z) = z.1 := fun z ↦ by
      obtain ⟨p, hp, hpz⟩ := z.2
      refine ⟨?_, (hg _).2⟩
      have : g' z = p := F.apply_injective ((hg _).2.trans hpz.symm)
      exact this ▸ hp
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    exact ((h.continuous_of_comp (hM β) hg').comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun x ↦ x.2)).congr
        fun x ↦ rfl

/-- Moves alike over corresponding parameters are alike on the ambient space. -/
theorem apply_eq_of_time {F' : AmbientMove n a.len} {F : AmbientMove n b.len} {f : a ⟶ b}
    (hmix : ∀ s, F'.mix s = F.mix (TopologicalSimplex.map f s))
    (hshift : ∀ s, F'.shift s = F.shift (TopologicalSimplex.map f s))
    (htime : ∀ i x s, F'.time i (x, s) = F.time i (x, TopologicalSimplex.map f s))
    (e : Ambient n) (s : TopologicalSimplex a.len) :
    F'.apply (e, s) = ((F.apply (e, TopologicalSimplex.map f s)).1, s) := by
  refine Prod.ext (Prod.ext ?_ (funext fun i ↦ htime i _ s)) rfl
  show shiftMix _ _ e.1 = shiftMix _ _ e.1
  rw [hmix, hshift]

/-- Moves alike over corresponding parameters have the same derivatives. -/
theorem tangentMap_eq_of_time {F' : AmbientMove n a.len} {F : AmbientMove n b.len} {f : a ⟶ b}
    (hmix : ∀ s, F'.mix s = F.mix (TopologicalSimplex.map f s))
    (htime : ∀ i x s, F'.time i (x, s) = F.time i (x, TopologicalSimplex.map f s))
    (e v : Ambient n) (s : TopologicalSimplex a.len) :
    F'.tangentMap (e, s) v = F.tangentMap (e, TopologicalSimplex.map f s) v := by
  refine Prod.ext ?_ (funext fun i ↦ ?_)
  · show shiftMix _ 0 v.1 = shiftMix _ 0 v.1
    rw [hmix]
  · show deriv (fun x ↦ F'.time i (x, s)) (e.2 i) * v.2 i = _
    simp only [htime]
    rfl

/-- A move which changes nothing at a parameter fixes the points over it. -/
theorem apply_eq_self {p : Point n l} (hmix : F.mix p.2 = 0) (hshift : F.shift p.2 = 0)
    (htime : ∀ i x, F.time i (x, p.2) = x) : F.apply p = p := by
  refine Prod.ext (Prod.ext ?_ (funext fun i ↦ htime i _)) rfl
  show shiftMix (F.mix p.2) (F.shift p.2) p.1.1 = p.1.1
  rw [hmix, hshift, Set.Icc.coe_zero, shiftMix_zero]

/-- A move which changes nothing at a parameter has the identity as derivative over it. -/
theorem tangentMap_eq_self {p : Point n l} (hmix : F.mix p.2 = 0)
    (htime : ∀ i x, F.time i (x, p.2) = x) (v : Ambient n) : F.tangentMap p v = v := by
  refine Prod.ext ?_ (funext fun i ↦ ?_)
  · show shiftMix (F.mix p.2) 0 v.1 = v.1
    rw [hmix, Set.Icc.coe_zero, shiftMix_zero]
  · show deriv (fun x ↦ F.time i (x, p.2)) (p.1.2 i) * v.2 i = v.2 i
    simp [htime]

end AmbientMove

namespace BordismFamily

/-- A family moved to the grid to which the move maps its grid. -/
noncomputable def move (σ : BordismFamily n m k l) (F : AmbientMove n l) (J : IntervalGrid k l)
    (h : F.MapsGrid σ.intervals J) : BordismFamily n m k l where
  intervals := J
  part β := F.apply '' σ.part β
  isBordismFamily β := h.isBordismFamily (σ.isBordismFamily β)
  disjoint _ _ hne := disjoint_image_of_injective F.apply_injective (σ.disjoint hne)

/-- The union of the parts of a moved family is the image of the union of the parts. -/
theorem total_move (σ : BordismFamily n m k l) (F : AmbientMove n l) (J : IntervalGrid k l)
    (h : F.MapsGrid σ.intervals J) : (σ.move F J h).total = F.apply '' σ.total :=
  image_iUnion.symm

/-- A move which changes nothing leaves a family unchanged. -/
theorem move_eq_self (σ : BordismFamily n m k l) {F : AmbientMove n l} {J : IntervalGrid k l}
    (h : F.MapsGrid σ.intervals J) (hJ : J = σ.intervals) (hF : ∀ p, F.apply p = p) :
    σ.move F J h = σ :=
  BordismFamily.ext hJ (funext fun _ ↦ (image_congr fun p _ ↦ hF p).trans (image_id' _))

/-- Moving commutes with reindexing by moves alike over corresponding parameters. -/
theorem move_reindex (σ : BordismFamily n m k b.len) {F : AmbientMove n b.len}
    {J : IntervalGrid k b.len} (h : F.MapsGrid σ.intervals J)
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) {F' : AmbientMove n a.len}
    {J' : IntervalGrid k' a.len} (h' : F'.MapsGrid (σ.intervals.reindex g f) J')
    (hJ : J' = J.reindex g f)
    (hF : ∀ e s, F'.apply (e, s) = ((F.apply (e, TopologicalSimplex.map f s)).1, s)) :
    (σ.reindex some g f).move F' J' h' = (σ.move F J h).reindex some g f := by
  subst hJ
  refine BordismFamily.ext rfl (funext fun β ↦ Set.ext fun p ↦ ?_)
  rw [mem_reindex_part]
  constructor
  · rintro ⟨⟨e, s⟩, hp, rfl⟩
    obtain ⟨hbox, hp⟩ := (σ.mem_reindex_part g f).1 hp
    refine ⟨(h'.mem_box_iff _).2 hbox, (e, TopologicalSimplex.map f s), hp, ?_⟩
    rw [hF]
    rfl
  · rintro ⟨hbox, ⟨e, t⟩, hp, hpe⟩
    obtain rfl : t = TopologicalSimplex.map f p.2 := congrArg Prod.snd hpe
    have hp' : F'.apply (e, p.2) = p := (hF e p.2).trans (Prod.ext (Prod.ext_iff.1 hpe).1 rfl)
    refine ⟨(e, p.2), (σ.mem_reindex_part g f).2 ⟨(h'.mem_box_iff _).1 ?_, hp⟩, hp'⟩
    rwa [← AmbientMove.timeParam_apply, hp']

end BordismFamily

/-- The derivative of a move carries the tangent spaces of the union of the parts of a family
onto those of the moved family. -/
theorem AmbientMove.MapsGrid.map_verticalTangent_total {σ : BordismFamily n m k a.len}
    {F : AmbientMove n a.len} {J : IntervalGrid k a.len} (h : F.MapsGrid σ.intervals J)
    {p : Point n a.len} (hp : p ∈ σ.total) :
    (verticalTangent σ.total p).map (F.tangentMap p) =
      verticalTangent (σ.move F J h).total (F.apply p) := by
  obtain ⟨hd, -⟩ := σ.finrank_verticalTangent_total hp
  obtain ⟨hd', hfin⟩ := (σ.move F J h).finrank_verticalTangent_total
    (show F.apply p ∈ (σ.move F J h).total from σ.total_move F J h ▸ mem_image_of_mem _ hp)
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · exact (F.map_verticalTangent_le σ.total p).trans (by rw [σ.total_move F J h])
  · rw [← (Submodule.equivMapOfInjective _ (F.tangentMap_injective p) _).finrank_eq, hd, hd']

variable {D : FieldType n}

/-- A field on a moved family with values the moved values. -/
theorem AmbientMove.MapsGrid.exists_tangentField {I J : IntervalGrid k a.len}
    {M : Set (Point n a.len)} {F : AmbientMove n a.len} (h : F.MapsGrid I J)
    (hM : IsBordismFamily I M) (φ : TangentField D M) :
    ∃ ψ : TangentField D (F.apply '' M), ∀ p (hp : p ∈ M),
      ψ.value ⟨F.apply p, mem_image_of_mem _ hp⟩ =
        D.map (F.tangentMap p) (φ.value ⟨p, hp⟩) := by
  choose g hgM hgF using fun y : F.apply '' M ↦ y.2
  have hg : Continuous g := h.continuous_of_comp hM fun y ↦ ⟨hgM y, hgF y⟩
  refine ⟨{
    value := fun y ↦ D.map (F.tangentMap (g y)) (φ.value ⟨g y, hgM y⟩)
    continuous_value := D.continuous_map
      (F.continuous_tangentMap.comp ((hg.comp continuous_fst).prodMk continuous_snd))
      (φ.continuous_value.comp (hg.subtype_mk _))
    isAdmissible := fun y ↦ by
      have := D.isAdmissible_map (φ.isAdmissible ⟨g y, hgM y⟩)
        (F.tangentMap_injective (g y)).injOn
      rwa [h.map_verticalTangent hM (hgM y), hgF y] at this }, fun p hp ↦ ?_⟩
  have hinv : g ⟨F.apply p, mem_image_of_mem _ hp⟩ = p := F.apply_injective (hgF _)
  show D.map (F.tangentMap (g _)) (φ.value ⟨g _, _⟩) = _
  rw [φ.value_congr hinv _ hp, hinv]

namespace StructuredFamily

variable (σ : StructuredFamily (fieldStructure D) m k a) (F : AmbientMove n a.len)
  (J : IntervalGrid k a.len) (h : F.MapsGrid σ.family.intervals J)

/-- The derivative of the move carries the field of a family to the moved family. -/
theorem exists_field_move :
    ∃ ψ : TangentField D (σ.family.move F J h).total,
      ∀ p (hp : p ∈ σ.family.total) (hp' : F.apply p ∈ (σ.family.move F J h).total),
        ψ.value ⟨F.apply p, hp'⟩ =
          D.map (F.tangentMap p) ((σ.str : TangentField D σ.family.total).value ⟨p, hp⟩) := by
  rw [σ.family.total_move F J h]
  let φ : TangentField D σ.family.total := σ.str
  choose g hgM hgF using fun y : F.apply '' σ.family.total ↦ y.2
  have hg : Continuous g := h.continuous_of_comp_iUnion σ.family.isBordismFamily
    fun y ↦ ⟨hgM y, hgF y⟩
  refine ⟨{
    value := fun y ↦ D.map (F.tangentMap (g y)) (φ.value ⟨g y, hgM y⟩)
    continuous_value := D.continuous_map
      (F.continuous_tangentMap.comp ((hg.comp continuous_fst).prodMk continuous_snd))
      (φ.continuous_value.comp (hg.subtype_mk _))
    isAdmissible := fun y ↦ by
      have := D.isAdmissible_map (φ.isAdmissible ⟨g y, hgM y⟩) (F.tangentMap_injective (g y)).injOn
      rwa [h.map_verticalTangent_total (hgM y), σ.family.total_move F J h, hgF y] at this },
    fun p hp hp' ↦ ?_⟩
  have hinv : g ⟨F.apply p, hp'⟩ = p := F.apply_injective (hgF _)
  show D.map (F.tangentMap (g _)) (φ.value ⟨g _, _⟩) = _
  rw [φ.value_congr hinv _ hp, hinv]

/-- A family with a field, moved, the field carried along by the derivative of the move. -/
noncomputable def move : StructuredFamily (fieldStructure D) m k a :=
  ⟨σ.family.move F J h, (exists_field_move σ F J h).choose⟩

/-- The values of a moved family are the moved values. -/
theorem value_move (p : Point n a.len) (hp : p ∈ σ.family.total)
    (hp' : F.apply p ∈ (σ.move F J h).family.total) :
    ((σ.move F J h).str : TangentField D _).value ⟨_, hp'⟩ =
      D.map (F.tangentMap p) ((σ.str : TangentField D σ.family.total).value ⟨p, hp⟩) :=
  (exists_field_move σ F J h).choose_spec p hp hp'

variable {σ F J h}

/-- A move which changes nothing leaves a family with a field unchanged. -/
theorem move_eq_self (hJ : J = σ.family.intervals) (hmix : ∀ s, F.mix s = 0)
    (hshift : ∀ s, F.shift s = 0) (htime : ∀ i x s, F.time i (x, s) = x) :
    σ.move F J h = σ := by
  have hF : ∀ p, F.apply p = p := fun p ↦
    F.apply_eq_self (hmix _) (hshift _) (htime · · p.2)
  refine eq_of_value_eq (σ.family.move_eq_self h hJ hF) fun p hp hp' ↦ ?_
  have hp'' : F.apply p ∈ (σ.move F J h).family.total := (hF p).symm ▸ hp
  refine (TangentField.value_congr _ (hF p).symm hp hp'').trans
    ((value_move σ F J h p hp' hp'').trans
    ?_)
  rw [show F.tangentMap p = LinearMap.id from
    LinearMap.ext (F.tangentMap_eq_self (hmix _) (htime · · p.2))]
  exact D.map_id _

/-- Moving commutes with reindexing by moves alike over corresponding parameters. -/
theorem move_reindex (σ : StructuredFamily (fieldStructure D) m k b)
    (F : AmbientMove n b.len) (J : IntervalGrid k b.len) (h : F.MapsGrid σ.family.intervals J)
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) (F' : AmbientMove n a.len)
    (J' : IntervalGrid k' a.len) (h' : F'.MapsGrid (σ.reindex some g f).family.intervals J')
    (hJ : J' = J.reindex g f) (hmix : ∀ s, F'.mix s = F.mix (TopologicalSimplex.map f s))
    (hshift : ∀ s, F'.shift s = F.shift (TopologicalSimplex.map f s))
    (htime : ∀ i x s, F'.time i (x, s) = F.time i (x, TopologicalSimplex.map f s)) :
    (σ.reindex some g f).move F' J' h' = (σ.move F J h).reindex some g f := by
  refine eq_of_value_eq (σ.family.move_reindex h g f h' hJ
    fun e s ↦ AmbientMove.apply_eq_of_time hmix hshift htime e s) fun p hp hp' ↦ ?_
  obtain ⟨⟨e, s⟩, hq, rfl⟩ := ((σ.reindex some g f).family.total_move F' J' h' ▸ hp :)
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hq
  have hq' : (e, TopologicalSimplex.map f s) ∈ σ.family.total :=
    σ.family.mem_total_of_mem_part ((σ.family.mem_reindex_part g f).1 hβ).2
  have hF : ((F'.apply (e, s)).1, TopologicalSimplex.map f (F'.apply (e, s)).2) =
      F.apply (e, TopologicalSimplex.map f s) :=
    Prod.ext (Prod.ext_iff.1 (AmbientMove.apply_eq_of_time hmix hshift htime e s)).1 rfl
  refine (value_move (σ.reindex some g f) F' J' h' (e, s) hq hp).trans (Eq.symm ?_)
  have hq'' : F.apply (e, TopologicalSimplex.map f s) ∈ (σ.move F J h).family.total :=
    (σ.family.total_move F J h).symm ▸ mem_image_of_mem _ hq'
  refine Eq.trans ?_ ((value_move σ F J h _ hq' hq'').trans ?_)
  · exact TangentField.value_congr _ hF (hF ▸ hq'') hq''
  rw [show F'.tangentMap (e, s) = F.tangentMap (e, TopologicalSimplex.map f s) from
    LinearMap.ext fun v ↦ AmbientMove.tangentMap_eq_of_time hmix htime e v s]
  rfl

end StructuredFamily

end Canon.Bordism
