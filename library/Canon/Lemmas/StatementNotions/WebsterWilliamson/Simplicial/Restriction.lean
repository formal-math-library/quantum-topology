import Canon.Lemmas.StatementNotions.WebsterWilliamson.Simplicial.InverseImage

/-!
# Restriction of sheaves along functors between sites of schemes

Let `ρ` be a functor between two sites of schemes that identifies the étale morphisms over a scheme
with those over its image. A sheaf on the target and its restriction have the same properties near
the points of a scheme.

## Main definitions

* `WebsterWilliamson.IsEtaleFibration ρ V W`: the functor identifies the étale morphisms.
-/

open CategoryTheory Opposite

namespace WebsterWilliamson

open SchemeSite

variable {C D : Type 1} [Category.{0} C] [Category.{0} D]

/-- A functor between sites of schemes is a fibration for étale morphisms, if the étale morphisms to
the image of an object come from étale morphisms to the object, and morphisms to étale objects lift
when they do so over the base. -/
structure IsEtaleFibration (ρ : D ⥤ C) (V : MorphismProperty D) (W : MorphismProperty C) :
    Prop where
  map_mem {p q : D} {f : p ⟶ q} (hf : V f) : W (ρ.map f)
  exists_lift {p : D} {r : C} (b : r ⟶ ρ.obj p) (hb : W b) : ∃ (q : D) (f : q ⟶ p)
    (e : ρ.obj q ≅ r), V f ∧ ρ.map f = e.hom ≫ b
  exists_map {p q r : D} (h : p ⟶ r) (b : q ⟶ r) (hb : V b) (g : ρ.obj p ⟶ ρ.obj q)
    (e : g ≫ ρ.map b = ρ.map h) : ∃ f : p ⟶ q, f ≫ b = h ∧ ρ.map f = g

namespace IsEtaleFibration

variable {ρ : D ⥤ C} {V : MorphismProperty D} {W : MorphismProperty C} {Sp : C ⥤ TopCat.{0}}
  {R : Type} [CommRing R] {K : Cᵒᵖ ⥤ ModuleCat.{0} R} {p : D} (hρ : IsEtaleFibration ρ V W)

include hρ

/-- A section vanishes near the same points on both sites. -/
theorem vanishesAt_iff {s : K.obj (op (ρ.obj p))} {P : Sp.obj (ρ.obj p)} :
    VanishesAt (ρ ⋙ Sp) V (ρ.op ⋙ K) s P ↔ VanishesAt Sp W K s P := by
  refine ⟨fun ⟨q, f, hf, hP, h⟩ ↦ ⟨ρ.obj q, ρ.map f, hρ.map_mem hf, hP, h⟩, ?_⟩
  rintro ⟨r, b, hb, ⟨P, rfl⟩, h⟩
  obtain ⟨q, f, e, hf, h'⟩ := hρ.exists_lift b hb
  refine ⟨q, f, hf, ⟨Sp.map e.inv P, ?_⟩, ?_⟩
  · change Sp.map (ρ.map f) _ = _
    rw [h', ← Functor.map_comp_apply, Iso.inv_hom_id_assoc]
  · change K.map (ρ.map f).op s = 0
    rw [h', op_comp, Functor.map_comp_apply, h, map_zero]

/-- If a sheaf is compatible with inverse images, then so is its restriction. -/
theorem isInverseImage {p q : D} {f : p ⟶ q} (h : IsInverseImage Sp W K (ρ.map f)) :
    IsInverseImage (ρ ⋙ Sp) V (ρ.op ⋙ K) f := by
  intro p q c d f hc hd w T
  replace h := h (ρ.map c) (ρ.map d) (ρ.map f) (hρ.map_mem hc) (hρ.map_mem hd) (by
    rw [← ρ.map_comp, w, ρ.map_comp])
  refine ⟨fun t ↦ ?_, fun s hs ↦ hρ.vanishesAt_iff.2 ((h T).2 s (hρ.vanishesAt_iff.1 hs))⟩
  obtain ⟨p', q', a, b, g, s, ha, hb, ⟨T, rfl⟩, e, hs⟩ := (h T).1 t
  obtain ⟨p₁, a₁, i, ha₁, hi⟩ := hρ.exists_lift a ha
  obtain ⟨q₁, b₁, j, hb₁, hj⟩ := hρ.exists_lift b hb
  obtain ⟨g₁, h₁, h₂⟩ := hρ.exists_map (a₁ ≫ f) b₁ hb₁ (i.hom ≫ g ≫ j.inv) (by
    rw [hj, ρ.map_comp, hi]
    simp [e])
  refine ⟨p₁, q₁, a₁, b₁, g₁, K.map j.hom.op s, ha₁, hb₁, ⟨Sp.map i.inv T, ?_⟩, h₁.symm, ?_⟩
  · change Sp.map (ρ.map a₁) _ = _
    rw [hi, ← Functor.map_comp_apply, i.inv_hom_id_assoc]
  · change K.map (ρ.map a₁).op t = K.map (ρ.map g₁).op _
    rw [hi, h₂, op_comp, Functor.map_comp_apply, hs, ← Functor.map_comp_apply,
      ← Functor.map_comp_apply, ← op_comp, ← op_comp]
    simp

variable {J : GrothendieckTopology C} (hC : IsSchemeSite J Sp W)

include hC

/-- A sheaf is locally constant on the same subsets on both sites. -/
theorem isLocallyConstantOn_iff {Z : Set (Sp.obj (ρ.obj p))} :
    IsLocallyConstantOn (p := p) (ρ ⋙ Sp) V (ρ.op ⋙ K) Z ↔ IsLocallyConstantOn Sp W K Z := by
  constructor <;> intro h P hP
  · obtain ⟨q, f, hf, hP, M, hM, h⟩ := h P hP
    refine ⟨ρ.obj q, ρ.map f, hρ.map_mem hf, hP, M, hM, fun r b hb t T hT ↦ ?_⟩
    obtain ⟨q', g, e, hg, h'⟩ := hρ.exists_lift b hb
    have h₁ (v : K.obj (op (ρ.obj q))) : VanishesAt (ρ ⋙ Sp) V (ρ.op ⋙ K)
        (K.map e.hom.op t - K.map (ρ.map g).op v) (Sp.map e.inv T) ↔
          VanishesAt Sp W K (t - K.map b.op v) T := by
      refine hρ.vanishesAt_iff.trans ?_
      rw [h', op_comp, Functor.map_comp_apply, ← map_sub, hC.vanishesAt_map_iff,
        ← Functor.map_comp_apply, e.inv_hom_id, Functor.map_id_apply]
    refine (existsUnique_congr fun v : M ↦ h₁ v.1).1 (h q' g hg _ (Sp.map e.inv T) ?_)
    change Sp.map (ρ.map (g ≫ f)) _ ∈ Z
    rwa [← Functor.map_comp_apply, ρ.map_comp, h', Category.assoc, e.inv_hom_id_assoc]
  · obtain ⟨r, b, hb, ⟨P, rfl⟩, M, hM, h⟩ := h P hP
    obtain ⟨q, f, e, hf, h'⟩ := hρ.exists_lift b hb
    let M' := M.map (K.map e.hom.op).hom
    have hM' : Finite M' := .of_surjective (fun v : M ↦ ⟨K.map e.hom.op v, v, v.2, rfl⟩)
      fun ⟨_, v, hv, hv'⟩ ↦ ⟨⟨v, hv⟩, Subtype.ext hv'⟩
    refine ⟨q, f, hf, ⟨Sp.map e.inv P, ?_⟩, M', hM',
      fun q' g hg (t : K.obj (op (ρ.obj q'))) T hT ↦ ?_⟩
    · change Sp.map (ρ.map f) _ = _
      rw [h', ← Functor.map_comp_apply, e.inv_hom_id_assoc]
    · have h₁ (v : K.obj (op r)) : VanishesAt (ρ ⋙ Sp) V (ρ.op ⋙ K)
          (t - K.map (ρ.map g).op (K.map e.hom.op v)) T ↔
            VanishesAt Sp W K (t - K.map (ρ.map g ≫ e.hom).op v) T := by
        rw [op_comp, Functor.map_comp_apply]
        exact hρ.vanishesAt_iff
      obtain ⟨v, hv, hv'⟩ := h _ (ρ.map g ≫ e.hom)
        (hC.comp_mem (hρ.map_mem hg) (hC.of_isIso e.hom)) t T (by
          rw [Category.assoc, ← h', ← ρ.map_comp]
          exact hT)
      refine ⟨⟨_, v, v.2, rfl⟩, (h₁ v).2 hv, ?_⟩
      rintro ⟨_, w, hw, rfl⟩ h
      exact Subtype.ext congr(K.map e.hom.op ($(hv' ⟨w, hw⟩ ((h₁ w).1 h))).1)

/-- If a sheaf is compatible with inverse images and its restriction is constructible, then it is
constructible, when every scheme is covered by open subschemes with a map to the other site. -/
theorem exists_isLocallyConstantOn (hK : ∀ {p q : C} (f : p ⟶ q), IsInverseImage Sp W K f)
    (hρ' : ∀ (p : C) (P : Sp.obj p), ∃ (p' : C) (a : p' ⟶ p) (r : D), W a ∧
      Topology.IsOpenEmbedding (Sp.map a) ∧ P ∈ Set.range (Sp.map a) ∧ Nonempty (p' ⟶ ρ.obj r))
    (h : ∀ (r : D) (Z : Set (Sp.obj (ρ.obj r))), IsClosed Z → IsIrreducible Z →
      ∃ U, IsOpen U ∧ (Z ∩ U).Nonempty ∧
        IsLocallyConstantOn (p := r) (ρ ⋙ Sp) V (ρ.op ⋙ K) (Z ∩ U))
    (p : C) (Z : Set (Sp.obj p)) (hZ : IsIrreducible Z) :
    ∃ U, IsOpen U ∧ (Z ∩ U).Nonempty ∧ IsLocallyConstantOn Sp W K (Z ∩ U) := by
  obtain ⟨P, hP⟩ := hZ.1
  obtain ⟨p', a, r, ha, ha', ⟨P, rfl⟩, ⟨x⟩⟩ := hρ' p P
  have hZ' : IsIrreducible (Sp.map a ⁻¹' Z) := ⟨⟨P, hP⟩, hZ.2.preimage ha'⟩
  obtain ⟨U, hU, h₁, h₂⟩ := h r _ isClosed_closure (hZ'.image (Sp.map x)
    (Sp.map x).hom.continuous.continuousOn).closure
  obtain ⟨_, ⟨Q, hQ, rfl⟩, hQ'⟩ := (closure_inter_open_nonempty_iff hU).1 h₁
  refine ⟨Sp.map a '' (Sp.map x ⁻¹' U),
    ha'.isOpenMap _ (hU.preimage (Sp.map x).hom.continuous), ⟨_, hQ, Q, hQ', rfl⟩, ?_⟩
  have h₃ := hC.isLocallyConstantOn_preimage hK x ((hρ.isLocallyConstantOn_iff hC).1 h₂)
  refine (hC.isLocallyConstantOn_inter_range (Z := Z ∩ Sp.map a '' (Sp.map x ⁻¹' U)) ha
    (h₃.mono ?_)).mono fun y hy ↦ ⟨hy, hy.2.imp fun _ ↦ And.right⟩
  rintro y ⟨hy, y', hy', e⟩
  obtain rfl := ha'.injective e
  exact ⟨subset_closure ⟨_, hy, rfl⟩, hy'⟩

end IsEtaleFibration

end WebsterWilliamson
