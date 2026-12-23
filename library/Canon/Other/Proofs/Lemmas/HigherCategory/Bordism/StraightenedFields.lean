import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.KanFields
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.MovedField
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.StraightenedFramed

/-!
# Straightened families of bordisms with fields

A field on a labelled family is the same as fields on its parts, so straightened families of
bordisms with fields carry the moved fields of the parts.
-/

open CategoryTheory Set

namespace Canon.Bordism

variable {n m m' : ℕ} {k : Fin n → ℕ} {a b : SimplexCategory} {D : FieldType n}

/-- Fields of the parts of a labelled family give a field of their union. -/
theorem BordismFamily.exists_tangentField_total (τ : BordismFamily n m k a.len)
    (ψ : ∀ β, TangentField D (τ.part β)) :
    ∃ φ : TangentField D τ.total, ∀ β p (hp : p ∈ τ.part β),
      φ.value ⟨p, τ.mem_total_of_mem_part hp⟩ = (ψ β).value ⟨p, hp⟩ := by
  choose sel hsel using fun p : τ.total ↦ mem_iUnion.1 p.2
  let v : τ.total → D.Value := fun p ↦ (ψ (sel p)).value ⟨p, hsel p⟩
  have hv : ∀ β p (hp : p ∈ τ.part β),
      v ⟨p, τ.mem_total_of_mem_part hp⟩ = (ψ β).value ⟨p, hp⟩ := fun β p hp ↦ by
    have key : ∀ γ (hγ : p ∈ τ.part γ), (ψ γ).value ⟨p, hγ⟩ = (ψ β).value ⟨p, hp⟩ := fun γ hγ ↦ by
      by_cases hne : γ = β
      · subst hne
        rfl
      · exact absurd hp (disjoint_left.1 (τ.disjoint hne) hγ)
    exact key _ _
  refine ⟨{
    value := v
    continuous_value := (locallyFinite_of_finite fun β ↦ {p : τ.total | p.1 ∈ τ.part β}).continuous
      (iUnion_eq_univ_iff.2 fun p ↦ ⟨sel p, hsel p⟩)
      (fun β ↦ by
        convert isClosed_closure.preimage continuous_subtype_val using 1
        ext p
        refine ⟨fun h ↦ subset_closure h, fun h ↦ (τ.isBordismFamily β).isClosed p.1 h ?_⟩
        exact (τ.isBordismFamily (sel p)).mem_box _ (hsel p))
      fun β ↦ continuousOn_iff_continuous_domRestrict.2 <|
        ((ψ β).continuous_value.comp ((continuous_subtype_val.comp
          continuous_subtype_val).subtype_mk fun x ↦ x.2)).congr fun x ↦ (hv β x.1.1 x.2).symm
    isAdmissible := fun p ↦ ?_ }, hv⟩
  have h := (τ.isOpenPullback_part (sel p)).verticalTangent_eq (hsel p)
  rw [show verticalTangent τ.total p.1 = verticalTangent (τ.part (sel p)) p.1 by simpa using h.symm]
  exact (ψ (sel p)).isAdmissible ⟨p.1, hsel p⟩

namespace FieldFamily

/-- The field of a part of a fielded family. -/
noncomputable def partField (σ : StructuredFamily (fieldStructure D) m k a) (β : Fin m) :
    TangentField D (σ.family.part β) :=
  (σ.str : TangentField D σ.family.total).pull (σ.family.isOpenPullback_part β)

/-- The field of a part has the values of the family. -/
theorem value_partField (σ : StructuredFamily (fieldStructure D) m k a) (β : Fin m)
    {p : Point n a.len} (hp : p ∈ σ.family.part β) :
    (FieldFamily.partField σ β).value ⟨p, hp⟩ =
      (σ.str : TangentField D σ.family.total).value ⟨p, σ.family.mem_total_of_mem_part hp⟩ :=
  congrArg (σ.str : TangentField D σ.family.total).value (Subtype.ext
    (show ((p.1, TopologicalSimplex.map (𝟙 a) p.2) : Point n a.len) = p by simp))

/-- The values at equal points are equal. -/
theorem value_eq_of_eq (σ : StructuredFamily (fieldStructure D) m k a) {p q : Point n a.len}
    (h : p = q) (hp : p ∈ σ.family.total) (hq : q ∈ σ.family.total) :
    (σ.str : TangentField D σ.family.total).value ⟨p, hp⟩ =
      (σ.str : TangentField D σ.family.total).value ⟨q, hq⟩ := by
  subst h
  rfl

variable (Is : Fin m' → IntervalGrid k a.len) (J : IntervalGrid k a.len) (g : Fin m → Fin m')
  (M : Fin m → Set (Point n a.len)) (hM : ∀ β, IsBordismFamily (Is (g β)) (M β))
  (u b' : C(TopologicalSimplex a.len, unitInterval))
  (w : Fin m → C(TopologicalSimplex a.len, ℝ))
  (hJ : ∀ β, (Is (g β)).combine (IntervalGrid.common Is) u = J)
  (hd : Pairwise (Function.onFun Disjoint fun β ↦
    (AmbientMove.straighten (Is (g β)) u b' (w β)).apply '' M β))
  (φ : ∀ β, TangentField D (M β))

/-- The moved fields of the parts give a field on a straightened family. -/
theorem exists_fields_straightened :
    ∃ ψ : TangentField D (BordismFamily.straightened Is J g M hM u b' w hJ hd).total,
      ∀ β p (hp : p ∈ M β),
        ψ.value ⟨(AmbientMove.straighten (Is (g β)) u b' (w β)).apply p,
          BordismFamily.mem_total_of_mem_part _ ⟨p, hp, rfl⟩⟩ =
        D.map ((AmbientMove.straighten (Is (g β)) u b' (w β)).tangentMap p)
          ((φ β).value ⟨p, hp⟩) := by
  choose ψ hψ using fun β ↦
    (AmbientMove.mapsGrid_straighten Is (g β) u b' (w β)).exists_tangentField (hM β) (φ β)
  obtain ⟨Φ, hΦ⟩ := (BordismFamily.straightened Is J g M hM u b' w hJ
    hd).exists_tangentField_total ψ
  exact ⟨Φ, fun β p hp ↦ (hΦ β _ ⟨p, hp, rfl⟩).trans (hψ β p hp)⟩

/-- A straightened family, fielded by the moved fields of the parts. -/
noncomputable def straightened : StructuredFamily (fieldStructure D) m k a :=
  ⟨BordismFamily.straightened Is J g M hM u b' w hJ hd,
    (exists_fields_straightened Is J g M hM u b' w hJ hd φ).choose⟩

/-- The values of a straightened fielded family are the moved values. -/
theorem value_straightened (β : Fin m) (p : Point n a.len) (hp : p ∈ M β)
    (h : (AmbientMove.straighten (Is (g β)) u b' (w β)).apply p ∈
      (straightened Is J g M hM u b' w hJ hd φ).family.total) :
    ((straightened Is J g M hM u b' w hJ hd φ).str : TangentField D _).value ⟨_, h⟩ =
      D.map ((AmbientMove.straighten (Is (g β)) u b' (w β)).tangentMap p)
          ((φ β).value ⟨p, hp⟩) :=
  (exists_fields_straightened Is J g M hM u b' w hJ hd φ).choose_spec β p hp

end FieldFamily

namespace FieldFamily

variable {Is : Fin m' → IntervalGrid k a.len} {J : IntervalGrid k a.len} {g : Fin m → Fin m'}
  {M : Fin m → Set (Point n a.len)} {hM : ∀ β, IsBordismFamily (Is (g β)) (M β)}
  {u b₀ : C(TopologicalSimplex a.len, unitInterval)}
  {w : Fin m → C(TopologicalSimplex a.len, ℝ)}
  {hJ : ∀ β, (Is (g β)).combine (IntervalGrid.common Is) u = J}
  {hd : Pairwise (Function.onFun Disjoint fun β ↦
    (AmbientMove.straighten (Is (g β)) u b₀ (w β)).apply '' M β)}
  {φ : ∀ β, TangentField D (M β)}

/-- The fielded member of a straightened family depends only on the data at the parameter. -/
theorem sameMember_straightened (σ' : StructuredFamily (fieldStructure D) m k b)
    {I' : Fin m → IntervalGrid k b.len} {M' : Fin m → Set (Point n b.len)}
    {φ' : ∀ β, TangentField D (M' β)} {u' b' : C(TopologicalSimplex b.len, unitInterval)}
    {w' : Fin m → C(TopologicalSimplex b.len, ℝ)} {s : TopologicalSimplex a.len}
    {s' : TopologicalSimplex b.len}
    (hσ' : ∀ β, σ'.family.part β = (AmbientMove.straighten (I' β) u' b' (w' β)).apply '' M' β)
    (hvalue : ∀ β p (hp : p ∈ M' β)
      (h : (AmbientMove.straighten (I' β) u' b' (w' β)).apply p ∈ σ'.family.total),
      (σ'.str : TangentField D σ'.family.total).value ⟨_, h⟩ =
        D.map ((AmbientMove.straighten (I' β) u' b' (w' β)).tangentMap p) ((φ' β).value ⟨p, hp⟩))
    (hJ' : J.SameAt s σ'.family.intervals s') (hI : ∀ β, (Is (g β)).SameAt s (I' β) s')
    (hmem : ∀ β e, (e, s) ∈ M β ↔ (e, s') ∈ M' β)
    (hφ : ∀ β e (he : (e, s) ∈ M β) (he' : (e, s') ∈ M' β),
      (φ β).value ⟨_, he⟩ = (φ' β).value ⟨_, he'⟩)
    (hu : u s = u' s') (hb : b₀ s = b' s') (hw : ∀ β, w β s = w' β s') :
    (straightened Is J g M hM u b₀ w hJ hd φ).SameFieldMember s σ' s' := by
  have hfam := BordismFamily.sameMember_straightened (hM := hM) (hJ := hJ) (hd := hd) σ'.family
    hσ' hJ' hI hmem hu hb hw
  refine ⟨hfam, fun e he he' ↦ ?_⟩
  obtain ⟨β, ⟨e₀, t⟩, hp, hpe⟩ := mem_iUnion.1 he
  obtain rfl : t = s := congrArg Prod.snd hpe
  obtain rfl := (congrArg Prod.fst hpe).symm
  have hmem' := (hmem β e₀).1 hp
  have hpt : ((((AmbientMove.straighten (Is (g β)) u b₀ (w β)).apply (e₀, t)).1, s') :
      Point n b.len) = (AmbientMove.straighten (I' β) u' b' (w' β)).apply (e₀, s') :=
    Prod.ext (AmbientMove.apply_straighten_congr (hI β) hu hb (hw β) e₀) rfl
  refine (value_straightened Is J g M hM u b₀ w hJ hd φ β _ hp he).trans ?_
  refine Eq.trans ?_ (value_eq_of_eq σ' hpt he' (hpt ▸ he')).symm
  rw [hvalue β _ hmem', hφ β e₀ hp hmem']
  exact congrArg (D.map · _) (LinearMap.ext fun v ↦
    AmbientMove.tangentMap_straighten_congr (hI β) hu hb e₀ v)

/-- Where the parameters of the move vanish a straightened fielded family has the members it
had. -/
theorem sameMember_straightened_zero (σ' : StructuredFamily (fieldStructure D) m k a)
    {s : TopologicalSimplex a.len} (hJ' : J.SameAt s σ'.family.intervals s)
    (hmem : ∀ β e, (e, s) ∈ M β ↔ (e, s) ∈ σ'.family.part β)
    (hφ : ∀ β e (he : (e, s) ∈ M β) (he' : (e, s) ∈ σ'.family.part β),
      (φ β).value ⟨_, he⟩ = (FieldFamily.partField σ' β).value ⟨_, he'⟩)
    (hu : (u s : ℝ) = 0) (hb : (b₀ s : ℝ) = 0) (hw : ∀ β, w β s = 0) :
    (straightened Is J g M hM u b₀ w hJ hd φ).SameFieldMember s σ' s := by
  have hfam := BordismFamily.sameMember_straightened_zero (hM := hM) (hJ := hJ) (hd := hd)
    σ'.family hJ' hmem hu hb hw
  refine ⟨hfam, fun e he he' ↦ ?_⟩
  obtain ⟨β, ⟨e₀, t⟩, hp, hpe⟩ := mem_iUnion.1 he
  obtain rfl : t = s := congrArg Prod.snd hpe
  obtain rfl := (congrArg Prod.fst hpe).symm
  have hfix := AmbientMove.apply_straighten_zero (Is (g β)) u b₀ (w β) (p := (e₀, t)) hu hb (hw β)
  have hmem' := (hmem β e₀).1 hp
  refine (value_straightened Is J g M hM u b₀ w hJ hd φ β _ hp he).trans ?_
  refine Eq.trans ?_ (value_eq_of_eq σ' (show _ = ((e₀, t) : Point n a.len) from hfix) he'
    (σ'.family.mem_total_of_mem_part hmem')).symm
  rw [hφ β e₀ hp hmem', value_partField]
  exact (congrArg (D.map · _) (LinearMap.ext fun v ↦
    AmbientMove.tangentMap_straighten_zero (Is (g β)) u b₀ (w β) e₀ v hu hb :
      (AmbientMove.straighten (Is (g β)) u b₀ (w β)).tangentMap (e₀, t) = LinearMap.id)).trans
    (D.map_id _)

end FieldFamily

end Canon.Bordism
