import Canon.Lemmas.CategoryTheory.Sites.CartesianSheaf
import Canon.StatementNotions.WebsterWilliamson.SimplicialSheaf

/-!
# Inverse images on sites of schemes

Two descriptions of the sheaves that are compatible with inverse images agree: one by the points of
schemes, the other by coverings.

## Main definitions

* `WebsterWilliamson.IsSchemeSite J Sp W`: the coverings of the topology `J` are the étale ones.
* `WebsterWilliamson.SchemeSite.IsInverseImageOnSections Sp W K f`: the condition on the sections on
  two schemes that an inverse image satisfies.

## Main results

* `WebsterWilliamson.IsSchemeSite.isCartesian_iff`
-/

open CategoryTheory Opposite

namespace WebsterWilliamson

open SchemeSite

variable {C : Type 1} [Category.{0} C]

/-- A site of schemes has étale coverings, if a sieve covers a scheme whenever every point of the
scheme lies in the image of an étale morphism of the sieve, and étale morphisms have base
changes. -/
structure IsSchemeSite (J : GrothendieckTopology C) (Sp : C ⥤ TopCat.{0}) (W : MorphismProperty C) :
    Prop where
  of_isIso {p q : C} (f : p ⟶ q) [IsIso f] : W f
  comp_mem {p q r : C} {f : p ⟶ q} {g : q ⟶ r} (hf : W f) (hg : W g) : W (f ≫ g)
  mem_iff {p : C} {S : Sieve p} : S ∈ J p ↔ ∀ P : Sp.obj p, ∃ (q : C) (f : q ⟶ p), S f ∧ W f ∧
    P ∈ Set.range (Sp.map f)
  exists_pullback {p q r : C} (f : p ⟶ r) (h : q ⟶ r) (hh : W h) (P : Sp.obj p) (Q : Sp.obj q)
    (hPQ : Sp.map f P = Sp.map h Q) : ∃ (s : C) (h' : s ⟶ p) (f' : s ⟶ q) (T : Sp.obj s), W h' ∧
      h' ≫ f = f' ≫ h ∧ Sp.map h' T = P ∧ Sp.map f' T = Q

/-- Near every point, a section on `p` is the inverse image of a section on an étale neighbourhood
in `q`, and the inverse image of a section on `q` vanishes only where the section vanishes. This
does not say anything about the sections on étale schemes over `p` and `q`. -/
def SchemeSite.IsInverseImageOnSections (Sp : C ⥤ TopCat.{0}) (W : MorphismProperty C) {R : Type}
    [CommRing R] (K : Cᵒᵖ ⥤ ModuleCat.{0} R) {p q : C} (f : p ⟶ q) : Prop :=
  ∀ T : Sp.obj p,
    (∀ t : K.obj (op p), ∃ (p' q' : C) (a : p' ⟶ p) (b : q' ⟶ q) (g : p' ⟶ q')
      (s : K.obj (op q')), W a ∧ W b ∧ T ∈ Set.range (Sp.map a) ∧ a ≫ f = g ≫ b ∧
        K.map a.op t = K.map g.op s) ∧
    ∀ s : K.obj (op q), VanishesAt Sp W K (K.map f.op s) T →
      VanishesAt Sp W K s (Sp.map f T)

/-- A sheaf that is locally constant on a subset is locally constant on smaller subsets. -/
theorem SchemeSite.IsLocallyConstantOn.mono {Sp : C ⥤ TopCat.{0}} {W : MorphismProperty C}
    {R : Type} [CommRing R] {K : Cᵒᵖ ⥤ ModuleCat.{0} R} {p : C} {Z Z' : Set (Sp.obj p)}
    (h : IsLocallyConstantOn Sp W K Z) (hZ : Z' ⊆ Z) : IsLocallyConstantOn Sp W K Z' := by
  intro P hP
  obtain ⟨q, f, hf, hP, V, hV, h⟩ := h P (hZ hP)
  exact ⟨q, f, hf, hP, V, hV, fun r g hg t T hT ↦ h r g hg t T (hZ hT)⟩

section

variable {Sp : C ⥤ TopCat.{0}} {W : MorphismProperty C} {R : Type} [CommRing R]
  {K L : Cᵒᵖ ⥤ ModuleCat.{0} R} (i : K ≅ L) {p : C}

/-- Isomorphisms of sheaves keep the points near which a section vanishes. -/
theorem SchemeSite.vanishesAt_iso_iff {s : K.obj (op p)} {P : Sp.obj p} :
    VanishesAt Sp W L (i.hom.app _ s) P ↔ VanishesAt Sp W K s P := by
  refine exists_congr fun q ↦ exists_congr fun f ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [← NatTrans.naturality_apply]
  exact ⟨fun h ↦ by simpa using congrArg (i.inv.app _) h, fun h ↦ by rw [h, map_zero]⟩

include i in
/-- A sheaf that is isomorphic to a locally constant one is locally constant. -/
theorem SchemeSite.IsLocallyConstantOn.of_iso {Z : Set (Sp.obj p)}
    (h : IsLocallyConstantOn Sp W K Z) : IsLocallyConstantOn Sp W L Z := by
  intro P hP
  obtain ⟨q, f, hf, hP, V, hV, h⟩ := h P hP
  refine ⟨q, f, hf, hP, V.map (i.hom.app (op q)).hom, .of_surjective
    (fun v : V ↦ ⟨i.hom.app _ v, v, v.2, rfl⟩) fun ⟨_, v, hv, hv'⟩ ↦ ⟨⟨v, hv⟩, Subtype.ext hv'⟩,
    fun r g hg t T hT ↦ ?_⟩
  have h₁ (v : K.obj (op q)) : VanishesAt Sp W L (t - L.map g.op (i.hom.app _ v)) T ↔
      VanishesAt Sp W K (i.inv.app _ t - K.map g.op v) T := by
    rw [← vanishesAt_iso_iff i, map_sub, NatTrans.naturality_apply]
    simp
  obtain ⟨v, hv, hv'⟩ := h r g hg (i.inv.app _ t) T hT
  refine ⟨⟨_, v, v.2, rfl⟩, (h₁ v).2 hv, ?_⟩
  rintro ⟨_, w, hw, rfl⟩ h
  exact Subtype.ext congr(i.hom.app _ ($(hv' ⟨w, hw⟩ ((h₁ w).1 h))).1)

end

namespace IsSchemeSite

variable {J : GrothendieckTopology C} {Sp : C ⥤ TopCat.{0}} {W : MorphismProperty C}
  (hC : IsSchemeSite J Sp W) {R : Type} [CommRing R] {K : Cᵒᵖ ⥤ ModuleCat.{0} R}

include hC

/-- The condition on the sections on `p` and `q`. -/
theorem sections {p q : C} {f : p ⟶ q} (h : IsInverseImage Sp W K f) :
    IsInverseImageOnSections Sp W K f :=
  h (𝟙 p) (𝟙 q) f (hC.of_isIso _) (hC.of_isIso _) (by simp)

/-- A sheaf on a site of schemes is compatible with inverse images near all points if and only if it
is compatible with inverse images on coverings. -/
theorem isCartesian_iff : Presheaf.IsCartesian J W K ↔
    ∀ {p q : C} (f : p ⟶ q), IsInverseImage Sp W K f := by
  refine ⟨fun hK {_ _} _ p q _ _ f _ _ _ T ↦
    ⟨fun t ↦ ?_, fun s ⟨p₁, a₁, ha₁, ⟨T₁, hT₁⟩, h₁⟩ ↦ ?_⟩, fun hK ↦
    ⟨fun {p q} f t ↦ (hC.mem_iff).2 fun T ↦ ?_, fun {p q} f s hs ↦
      (hC.mem_iff).2 fun T ↦ ?_⟩⟩
  · obtain ⟨p', a, ⟨q', b, g, s, hb, e, h⟩, ha, hT⟩ := hC.mem_iff.1 (hK.sectionSieve_mem f t) T
    exact ⟨p', q', a, b, g, s, ha, hb, hT, e, h⟩
  · have h₂ : K.map (a₁ ≫ f).op s = 0 := by
      rw [op_comp, Functor.map_comp_apply, h₁]
    obtain ⟨p₂, a₂, ⟨q', b, g, hb, e, h⟩, -, ⟨T₂, hT₂⟩⟩ :=
      hC.mem_iff.1 (hK.vanishingSieve_mem (a₁ ≫ f) s h₂) T₁
    refine ⟨q', b, hb, ⟨Sp.map g T₂, ?_⟩, h⟩
    rw [← Functor.map_comp_apply, ← e, Functor.map_comp_apply, Functor.map_comp_apply, hT₂, hT₁]
  · obtain ⟨p', q', a, b, g, s, ha, hb, hT, e, h⟩ := (hC.sections (hK f) T).1 t
    exact ⟨p', a, ⟨q', b, g, s, hb, e, h⟩, ha, hT⟩
  · obtain ⟨q', b, hb, ⟨Q, hQ⟩, h⟩ :=
      (hC.sections (hK f) T).2 s ⟨p, 𝟙 p, hC.of_isIso (𝟙 p), ⟨T, by simp⟩, by simp [hs]⟩
    obtain ⟨p', a, g, T', ha, e, rfl, -⟩ := hC.exists_pullback f b hb T Q hQ.symm
    exact ⟨p', a, ⟨q', b, g, hb, e, h⟩, ha, ⟨T', rfl⟩⟩

/-- A sheaf that is isomorphic to a constructible sheaf is constructible. -/
theorem isClosedUnderIsomorphisms_isConstructibleSheaf :
    (IsConstructibleSheaf (J := J) (R := R) Sp W).IsClosedUnderIsomorphisms where
  of_iso e h := by
    let i := (sheafToPresheaf _ _).mapIso e
    exact ⟨fun p Z hZ hZ' ↦ (h.1 p Z hZ hZ').imp fun _ h ↦ ⟨h.1, h.2.1, h.2.2.of_iso i⟩,
      hC.isCartesian_iff.1 ((hC.isCartesian_iff.2 h.2).of_iso i)⟩

/-- A section that vanishes near a point vanishes near the points over it. -/
theorem vanishesAt_map {p q : C} (f : p ⟶ q) {s : K.obj (op q)} {T : Sp.obj p}
    (h : VanishesAt Sp W K s (Sp.map f T)) : VanishesAt Sp W K (K.map f.op s) T := by
  obtain ⟨q', b, hb, ⟨Q, hQ⟩, h⟩ := h
  obtain ⟨p', a, g, T', ha, e, rfl, -⟩ := hC.exists_pullback f b hb T Q hQ.symm
  refine ⟨p', a, ha, ⟨T', rfl⟩, ?_⟩
  rw [← Functor.map_comp_apply, ← op_comp, e, op_comp, Functor.map_comp_apply, h, map_zero]

/-- A section that vanishes near a point of an étale scheme vanishes near its image. -/
theorem vanishesAt_of_map {p q : C} {f : p ⟶ q} (hf : W f) {s : K.obj (op q)} {T : Sp.obj p}
    (h : VanishesAt Sp W K (K.map f.op s) T) : VanishesAt Sp W K s (Sp.map f T) := by
  obtain ⟨p', a, ha, ⟨T', rfl⟩, h⟩ := h
  exact ⟨p', a ≫ f, hC.comp_mem ha hf, ⟨T', by simp⟩, by simpa using h⟩

/-- Isomorphisms keep the points near which a section vanishes. -/
theorem vanishesAt_map_iff {p q : C} (f : p ⟶ q) [IsIso f] {s : K.obj (op q)} {T : Sp.obj p} :
    VanishesAt Sp W K (K.map f.op s) T ↔ VanishesAt Sp W K s (Sp.map f T) :=
  ⟨hC.vanishesAt_of_map (hC.of_isIso f), hC.vanishesAt_map f⟩

/-- If a sheaf is locally constant on a subset of a scheme, then so is its inverse image on the
inverse image of the subset. -/
theorem isLocallyConstantOn_preimage (hK : ∀ {p q : C} (f : p ⟶ q), IsInverseImage Sp W K f)
    {p q : C} (f : p ⟶ q) {Z : Set (Sp.obj q)} (h : IsLocallyConstantOn Sp W K Z) :
    IsLocallyConstantOn Sp W K (Sp.map f ⁻¹' Z) := by
  intro P hP
  obtain ⟨q', b, hb, ⟨Q, hQ⟩, V, hV, h⟩ := h _ hP
  obtain ⟨p', a, g, T', ha, e, rfl, hT'⟩ := hC.exists_pullback f b hb P Q hQ.symm
  refine ⟨p', a, ha, ⟨T', rfl⟩, V.map (K.map g.op).hom, .of_surjective
    (fun v : V ↦ ⟨K.map g.op v, v, v.2, rfl⟩) fun ⟨_, v, hv, hv'⟩ ↦ ⟨⟨v, hv⟩, Subtype.ext hv'⟩, ?_⟩
  intro r c hc t T hT
  obtain ⟨r', q'', a', b', g', s, ha', hb', ⟨T, rfl⟩, e', hs⟩ := (hC.sections (hK (c ≫ g)) T).1 t
  have h₁ (v : K.obj (op q')) : VanishesAt Sp W K (t - K.map c.op (K.map g.op v)) (Sp.map a' T) ↔
      VanishesAt Sp W K (s - K.map b'.op v) (Sp.map g' T) := by
    have h₂ : K.map a'.op (t - K.map c.op (K.map g.op v)) = K.map g'.op (s - K.map b'.op v) := by
      rw [map_sub, map_sub, hs, ← Functor.map_comp_apply, ← Functor.map_comp_apply,
        ← Functor.map_comp_apply, ← op_comp, ← op_comp, ← op_comp, Category.assoc, e']
    exact ⟨fun h ↦ (hC.sections (hK g') T).2 _ (h₂ ▸ hC.vanishesAt_map a' h),
      fun h ↦ hC.vanishesAt_of_map ha' (h₂ ▸ hC.vanishesAt_map g' h)⟩
  have h₂ : Sp.map (b' ≫ b) (Sp.map g' T) = Sp.map f (Sp.map (c ≫ a) (Sp.map a' T)) := by
    simp only [← Functor.map_comp_apply, Category.assoc]
    rw [← reassoc_of% e', e]
  obtain ⟨v, hv, hv'⟩ := h q'' b' hb' s (Sp.map g' T) (h₂ ▸ hT)
  refine ⟨⟨_, v, v.2, rfl⟩, (h₁ v).2 hv, ?_⟩
  rintro ⟨_, w, hw, rfl⟩ h
  exact Subtype.ext congr(K.map g.op ($(hv' ⟨w, hw⟩ ((h₁ w).1 h))).1)

/-- A sheaf that is locally constant on the inverse image of a subset in an étale scheme is locally
constant on the subset, where it lies in the image of the étale scheme. -/
theorem isLocallyConstantOn_inter_range {p q : C} {f : p ⟶ q} (hf : W f) {Z : Set (Sp.obj q)}
    (h : IsLocallyConstantOn Sp W K (Sp.map f ⁻¹' Z)) :
    IsLocallyConstantOn Sp W K (Z ∩ Set.range (Sp.map f)) := by
  rintro _ ⟨hP, P, rfl⟩
  obtain ⟨r, g, hg, ⟨Q, rfl⟩, V, hV, h⟩ := h P hP
  refine ⟨r, g ≫ f, hC.comp_mem hg hf, ⟨Q, by simp⟩, V, hV, fun r' b hb t T hT ↦ h r' b hb t T ?_⟩
  simpa using hT.1

end IsSchemeSite

end WebsterWilliamson
