import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.MovedFraming
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Straightened
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TotalTangent

/-!
# Straightened families of framed bordisms

A framing of a labelled family is the same as framings of its parts, so straightened families of
framed bordisms are framed by the moved framings of the parts.
-/

open CategoryTheory Set

namespace Canon.Bordism

variable {n m m' : ℕ} {k : Fin n → ℕ} {a b : SimplexCategory}

/-- Framings of the parts of a labelled family give a framing of their union. -/
theorem BordismFamily.exists_framing_total (τ : BordismFamily n m k a.len)
    (ψ : ∀ β, Framing (τ.part β)) :
    ∃ φ : Framing τ.total, ∀ β p (hp : p ∈ τ.part β),
      φ.vec ⟨p, τ.mem_total_of_mem_part hp⟩ = (ψ β).vec ⟨p, hp⟩ := by
  choose sel hsel using fun p : τ.total ↦ mem_iUnion.1 p.2
  let v : τ.total → Fin n → Ambient n := fun p ↦ (ψ (sel p)).vec ⟨p, hsel p⟩
  have hv : ∀ β p (hp : p ∈ τ.part β),
      v ⟨p, τ.mem_total_of_mem_part hp⟩ = (ψ β).vec ⟨p, hp⟩ := fun β p hp ↦ by
    have key : ∀ γ (hγ : p ∈ τ.part γ), (ψ γ).vec ⟨p, hγ⟩ = (ψ β).vec ⟨p, hp⟩ := fun γ hγ ↦ by
      by_cases hne : γ = β
      · subst hne
        rfl
      · exact absurd hp (disjoint_left.1 (τ.disjoint hne) hγ)
    exact key _ _
  refine ⟨{
    vec := v
    continuous_vec := (locallyFinite_of_finite fun β ↦ {p : τ.total | p.1 ∈ τ.part β}).continuous
      (iUnion_eq_univ_iff.2 fun p ↦ ⟨sel p, hsel p⟩)
      (fun β ↦ by
        convert isClosed_closure.preimage continuous_subtype_val using 1
        ext p
        refine ⟨fun h ↦ subset_closure h, fun h ↦ (τ.isBordismFamily β).isClosed p.1 h ?_⟩
        exact (τ.isBordismFamily (sel p)).mem_box _ (hsel p))
      fun β ↦ continuousOn_iff_continuous_domRestrict.2 <|
        ((ψ β).continuous_vec.comp ((continuous_subtype_val.comp
          continuous_subtype_val).subtype_mk fun x ↦ x.2)).congr fun x ↦ (hv β x.1.1 x.2).symm
    linearIndependent := fun p ↦ (ψ (sel p)).linearIndependent _
    span_eq := fun p ↦ ((ψ (sel p)).span_eq _).trans ?_ }, hv⟩
  have h := (τ.isOpenPullback_part (sel p)).verticalTangent_eq (hsel p)
  simpa using h

namespace StructuredFamily

/-- The framing of a part of a framed family. -/
noncomputable def partFraming (σ : StructuredFamily (framingStructure n) m k a) (β : Fin m) :
    Framing (σ.family.part β) :=
  (σ.str : Framing σ.family.total).pull (σ.family.isOpenPullback_part β)

theorem vec_partFraming (σ : StructuredFamily (framingStructure n) m k a) (β : Fin m)
    {p : Point n a.len} (hp : p ∈ σ.family.part β) :
    (σ.partFraming β).vec ⟨p, hp⟩ =
      (σ.str : Framing σ.family.total).vec ⟨p, σ.family.mem_total_of_mem_part hp⟩ :=
  congrArg (σ.str : Framing σ.family.total).vec (Subtype.ext
    (show ((p.1, TopologicalSimplex.map (𝟙 a) p.2) : Point n a.len) = p by simp))

theorem vec_eq_of_eq (σ : StructuredFamily (framingStructure n) m k a) {p q : Point n a.len}
    (h : p = q) (hp : p ∈ σ.family.total) (hq : q ∈ σ.family.total) :
    (σ.str : Framing σ.family.total).vec ⟨p, hp⟩ =
      (σ.str : Framing σ.family.total).vec ⟨q, hq⟩ := by
  subst h
  rfl

variable (Is : Fin m' → IntervalGrid k a.len) (J : IntervalGrid k a.len) (g : Fin m → Fin m')
  (M : Fin m → Set (Point n a.len)) (hM : ∀ β, IsBordismFamily (Is (g β)) (M β))
  (u b' : C(TopologicalSimplex a.len, unitInterval))
  (w : Fin m → C(TopologicalSimplex a.len, ℝ))
  (hJ : ∀ β, (Is (g β)).combine (IntervalGrid.common Is) u = J)
  (hd : Pairwise (Function.onFun Disjoint fun β ↦
    (AmbientMove.straighten (Is (g β)) u b' (w β)).apply '' M β))
  (φ : ∀ β, Framing (M β))

theorem exists_framing_straightened :
    ∃ ψ : Framing (BordismFamily.straightened Is J g M hM u b' w hJ hd).total,
      ∀ β p (hp : p ∈ M β),
        ψ.vec ⟨(AmbientMove.straighten (Is (g β)) u b' (w β)).apply p,
          BordismFamily.mem_total_of_mem_part _ ⟨p, hp, rfl⟩⟩ =
        fun i ↦ (AmbientMove.straighten (Is (g β)) u b' (w β)).tangentMap p
          ((φ β).vec ⟨p, hp⟩ i) := by
  choose ψ hψ using fun β ↦
    (AmbientMove.mapsGrid_straighten Is (g β) u b' (w β)).exists_framing (hM β) (φ β)
  obtain ⟨Φ, hΦ⟩ := (BordismFamily.straightened Is J g M hM u b' w hJ hd).exists_framing_total ψ
  exact ⟨Φ, fun β p hp ↦ (hΦ β _ ⟨p, hp, rfl⟩).trans (hψ β p hp)⟩

/-- A straightened family, framed by the moved framings of the parts. -/
noncomputable def straightened : StructuredFamily (framingStructure n) m k a :=
  ⟨BordismFamily.straightened Is J g M hM u b' w hJ hd,
    (exists_framing_straightened Is J g M hM u b' w hJ hd φ).choose⟩

/-- The vectors of a straightened framed family are the moved vectors. -/
theorem vec_straightened (β : Fin m) (p : Point n a.len) (hp : p ∈ M β)
    (h : (AmbientMove.straighten (Is (g β)) u b' (w β)).apply p ∈
      (straightened Is J g M hM u b' w hJ hd φ).family.total) :
    ((straightened Is J g M hM u b' w hJ hd φ).str : Framing _).vec ⟨_, h⟩ =
      fun i ↦ (AmbientMove.straighten (Is (g β)) u b' (w β)).tangentMap p
        ((φ β).vec ⟨p, hp⟩ i) :=
  (exists_framing_straightened Is J g M hM u b' w hJ hd φ).choose_spec β p hp

end StructuredFamily

section Congr

variable {l l' : ℕ} {s : TopologicalSimplex l} {s' : TopologicalSimplex l'}

theorem AmbientMove.tangentMap_straighten_congr {I : IntervalGrid k l} {I' : IntervalGrid k l'}
    (hI : I.SameAt s I' s') {u b : C(TopologicalSimplex l, unitInterval)}
    {u' b' : C(TopologicalSimplex l', unitInterval)} {w : C(TopologicalSimplex l, ℝ)}
    {w' : C(TopologicalSimplex l', ℝ)} (hu : u s = u' s') (hb : b s = b' s') (e v : Ambient n) :
    (straighten I u b w).tangentMap (e, s) v = (straighten I' u' b' w').tangentMap (e, s') v := by
  refine Prod.ext ?_ (funext fun i ↦ ?_)
  · show shiftMix (b s) 0 v.1 = shiftMix (b' s') 0 v.1
    rw [hb]
  · show deriv (fun r ↦ (straighten I u b w).time i (r, s)) (e.2 i) * v.2 i = _
    rw [time_straighten_congr (b := b) (b' := b') hI hu w w' i]
    rfl

theorem AmbientMove.tangentMap_straighten_zero (I : IntervalGrid k l)
    (u b : C(TopologicalSimplex l, unitInterval)) (w : C(TopologicalSimplex l, ℝ))
    (e v : Ambient n) (hu : (u s : ℝ) = 0) (hb : (b s : ℝ) = 0) :
    (straighten I u b w).tangentMap (e, s) v = v := by
  refine Prod.ext ?_ (funext fun i ↦ ?_)
  · show shiftMix (b s) 0 v.1 = v.1
    rw [hb, shiftMix_zero]
  · show deriv (fun r ↦ (straighten I u b w).time i (r, s)) (e.2 i) * v.2 i = v.2 i
    simp [straighten, hu]

end Congr

namespace StructuredFamily

variable {Is : Fin m' → IntervalGrid k a.len} {J : IntervalGrid k a.len} {g : Fin m → Fin m'}
  {M : Fin m → Set (Point n a.len)} {hM : ∀ β, IsBordismFamily (Is (g β)) (M β)}
  {u b₀ : C(TopologicalSimplex a.len, unitInterval)}
  {w : Fin m → C(TopologicalSimplex a.len, ℝ)}
  {hJ : ∀ β, (Is (g β)).combine (IntervalGrid.common Is) u = J}
  {hd : Pairwise (Function.onFun Disjoint fun β ↦
    (AmbientMove.straighten (Is (g β)) u b₀ (w β)).apply '' M β)}
  {φ : ∀ β, Framing (M β)}

/-- The framed member of a straightened family depends only on the data at the parameter. -/
theorem sameMember_straightened (σ' : StructuredFamily (framingStructure n) m k b)
    {I' : Fin m → IntervalGrid k b.len} {M' : Fin m → Set (Point n b.len)}
    {φ' : ∀ β, Framing (M' β)} {u' b' : C(TopologicalSimplex b.len, unitInterval)}
    {w' : Fin m → C(TopologicalSimplex b.len, ℝ)} {s : TopologicalSimplex a.len}
    {s' : TopologicalSimplex b.len}
    (hσ' : ∀ β, σ'.family.part β = (AmbientMove.straighten (I' β) u' b' (w' β)).apply '' M' β)
    (hvec : ∀ β p (hp : p ∈ M' β)
      (h : (AmbientMove.straighten (I' β) u' b' (w' β)).apply p ∈ σ'.family.total),
      (σ'.str : Framing σ'.family.total).vec ⟨_, h⟩ = fun i ↦
        (AmbientMove.straighten (I' β) u' b' (w' β)).tangentMap p ((φ' β).vec ⟨p, hp⟩ i))
    (hJ' : J.SameAt s σ'.family.intervals s') (hI : ∀ β, (Is (g β)).SameAt s (I' β) s')
    (hmem : ∀ β e, (e, s) ∈ M β ↔ (e, s') ∈ M' β)
    (hφ : ∀ β e (he : (e, s) ∈ M β) (he' : (e, s') ∈ M' β),
      (φ β).vec ⟨_, he⟩ = (φ' β).vec ⟨_, he'⟩)
    (hu : u s = u' s') (hb : b₀ s = b' s') (hw : ∀ β, w β s = w' β s') :
    (straightened Is J g M hM u b₀ w hJ hd φ).SameMember s σ' s' := by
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
  refine (vec_straightened Is J g M hM u b₀ w hJ hd φ β _ hp he).trans ?_
  refine Eq.trans ?_ (vec_eq_of_eq σ' hpt he' (hpt ▸ he')).symm
  rw [hvec β _ hmem', hφ β e₀ hp hmem']
  funext i
  exact AmbientMove.tangentMap_straighten_congr (hI β) hu hb e₀ _

/-- Where the parameters of the move vanish a straightened framed family has the members it
had. -/
theorem sameMember_straightened_zero (σ' : StructuredFamily (framingStructure n) m k a)
    {s : TopologicalSimplex a.len} (hJ' : J.SameAt s σ'.family.intervals s)
    (hmem : ∀ β e, (e, s) ∈ M β ↔ (e, s) ∈ σ'.family.part β)
    (hφ : ∀ β e (he : (e, s) ∈ M β) (he' : (e, s) ∈ σ'.family.part β),
      (φ β).vec ⟨_, he⟩ = (σ'.partFraming β).vec ⟨_, he'⟩)
    (hu : (u s : ℝ) = 0) (hb : (b₀ s : ℝ) = 0) (hw : ∀ β, w β s = 0) :
    (straightened Is J g M hM u b₀ w hJ hd φ).SameMember s σ' s := by
  have hfam := BordismFamily.sameMember_straightened_zero (hM := hM) (hJ := hJ) (hd := hd)
    σ'.family hJ' hmem hu hb hw
  refine ⟨hfam, fun e he he' ↦ ?_⟩
  obtain ⟨β, ⟨e₀, t⟩, hp, hpe⟩ := mem_iUnion.1 he
  obtain rfl : t = s := congrArg Prod.snd hpe
  obtain rfl := (congrArg Prod.fst hpe).symm
  have hfix := AmbientMove.apply_straighten_zero (Is (g β)) u b₀ (w β) (p := (e₀, t)) hu hb (hw β)
  have hmem' := (hmem β e₀).1 hp
  refine (vec_straightened Is J g M hM u b₀ w hJ hd φ β _ hp he).trans ?_
  refine Eq.trans ?_ (vec_eq_of_eq σ' (show _ = ((e₀, t) : Point n a.len) from hfix) he'
    (σ'.family.mem_total_of_mem_part hmem')).symm
  rw [hφ β e₀ hp hmem', vec_partFraming]
  funext i
  exact AmbientMove.tangentMap_straighten_zero (Is (g β)) u b₀ (w β) e₀ _ hu hb

end StructuredFamily

end Canon.Bordism
