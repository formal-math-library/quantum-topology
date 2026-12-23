/-
Charts of orbibundles.
-/
import Canon.Lemmas.OpenCochains.Thom.Fibres
import Canon.Lemmas.OpenCochains.Thom.Linear
import Canon.Lemmas.OpenCochains.Thom.Quotient

/-!
# Charts of orbibundles

A chart of an orbibundle `q : W → B` of rank `m + 1` presents its part over an open set as the
quotient of a projection `Y × ℂ^(m + 1) → Y` by a finite group, where `Y` is open in a normed space
on which the group acts linearly, and the group acts linearly on the vectors.

## Main definitions

* `OpenCochains.OrbiChart`.

## Main results

* `OpenCochains.OrbiChart.exists_hasThomIso`: over the open subsets of its domain there is a
  relative class which restricts to the class of the origin on the fibres, and the product with it
  is an isomorphism, with coefficients in a field of characteristic zero.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set StableMappingClass.Moduli

noncomputable section

namespace OpenCochains

/-- The Thom isomorphism of a trivial bundle, for a set equal to the points off the zero section. -/
theorem hasThomIso_trivial_of_eq {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] {m : ℕ}
    {S : Set (X × (Fin (m + 1) → ℂ))} (hS : S = offZeroSection X m)
    {h : MapsTo (vectorPart X m) S ({0}ᶜ : Set (Fin (m + 1) → ℂ))}
    (η : relativeCocycles R (X × (Fin (m + 1) → ℂ)) R S (2 * m + 1 + 1))
    (hη : (Submodule.Quotient.mk η :
        relativeCohomology R (X × (Fin (m + 1) → ℂ)) R S (2 * (m + 1))) =
      relativeCohomology.map R R (2 * (m + 1)) (vectorPart X m) h (originClass R m)) :
    HasThomIso (basePart X m) η := by
  subst hS
  exact hasThomIso_trivial m η hη

variable {B W : Type} [TopologicalSpace B] [TopologicalSpace W]

/-- A chart of an orbibundle `q : W → B` of rank `m + 1`, with `D` the vectors other than zero. -/
structure OrbiChart (q : C(W, B)) (D : Set W) (m : ℕ) where
  /-- The group of the chart. -/
  G : Type
  [group : Group G]
  [finite : Finite G]
  /-- The space of the chart. -/
  N : Type
  [normedAddCommGroup : NormedAddCommGroup N]
  [normedSpace : NormedSpace ℝ N]
  /-- The action on the space. -/
  act : G →* (N →L[ℝ] N)
  /-- The action on the vectors. -/
  rep : G →* ((Fin (m + 1) → ℂ) →L[ℂ] (Fin (m + 1) → ℂ))
  /-- The domain of the chart of the base. -/
  source : Set N
  isOpen_source : IsOpen source
  act_mem : ∀ g, ∀ x ∈ source, act g x ∈ source
  /-- The chart of the base. -/
  toBase : N → B
  continuousOn_toBase : ContinuousOn toBase source
  isOpen_image_toBase : ∀ O ⊆ source, IsOpen O → IsOpen (toBase '' O)
  toBase_eq_iff : ∀ x ∈ source, ∀ y ∈ source, toBase x = toBase y ↔ ∃ g, act g x = y
  /-- The chart of the total space. -/
  toTotal : N × (Fin (m + 1) → ℂ) → W
  continuousOn_toTotal : ContinuousOn toTotal (source ×ˢ univ)
  isOpen_image_toTotal : ∀ O ⊆ source ×ˢ univ, IsOpen O → IsOpen (toTotal '' O)
  toTotal_eq_iff : ∀ x ∈ source, ∀ y ∈ source, ∀ v w,
    toTotal (x, v) = toTotal (y, w) ↔ ∃ g, act g x = y ∧ rep g v = w
  proj_toTotal : ∀ x ∈ source, ∀ v, q (toTotal (x, v)) = toBase x
  exists_toTotal : ∀ x ∈ source, ∀ w, q w = toBase x → ∃ v, toTotal (x, v) = w
  mem_iff : ∀ x ∈ source, ∀ v, toTotal (x, v) ∈ D ↔ v ≠ 0

variable {q : C(W, B)} {D : Set W} {m : ℕ}

namespace OrbiChart

variable (c : OrbiChart q D m)

instance : Group c.G := c.group

instance : Finite c.G := c.finite

instance : NormedAddCommGroup c.N := c.normedAddCommGroup

instance : NormedSpace ℝ c.N := c.normedSpace

/-- The fibre at a point of a chart. -/
def fibre (x : ↥c.source) : C(Fin (m + 1) → ℂ, W) :=
  ⟨fun v => c.toTotal (x.1, v), c.continuousOn_toTotal.comp_continuous (by fun_prop)
    fun _ => ⟨x.2, trivial⟩⟩

/-- A fibre respects the vectors other than zero. -/
theorem mapsTo_fibre (x : ↥c.source) :
    MapsTo (c.fibre x) ({0}ᶜ : Set (Fin (m + 1) → ℂ)) D :=
  fun v hv => (c.mem_iff x.1 x.2 v).2 hv

/-- The part of the domain over a subset of the base. -/
def part (V : Set B) : Set c.N :=
  c.source ∩ c.toBase ⁻¹' V

/-- The part over an open subset is open. -/
theorem isOpen_part {V : Set B} (hV : IsOpen V) : IsOpen (c.part V) :=
  c.continuousOn_toBase.isOpen_inter_preimage c.isOpen_source hV

/-- The chart of the base is invariant. -/
theorem toBase_act (g : c.G) {x : c.N} (hx : x ∈ c.source) : c.toBase (c.act g x) = c.toBase x :=
  ((c.toBase_eq_iff x hx _ (c.act_mem g x hx)).2 ⟨g, rfl⟩).symm

/-- The action on the part of the domain over a subset. -/
instance (V : Set B) : MulAction c.G ↥(c.part V) where
  smul g x := ⟨c.act g x.1, c.act_mem g _ x.2.1, by
    rw [mem_preimage, c.toBase_act g x.2.1]
    exact x.2.2⟩
  one_smul x := Subtype.ext (by
    change c.act 1 x.1 = x.1
    rw [map_one]
    rfl)
  mul_smul g h x := Subtype.ext (by
    change c.act (g * h) x.1 = c.act g (c.act h x.1)
    rw [map_mul]
    rfl)

/-- The action on the part of the domain of the total space over a subset. -/
instance (V : Set B) : MulAction c.G (↥(c.part V) × (Fin (m + 1) → ℂ)) where
  smul g p := (g • p.1, c.rep g p.2)
  one_smul p := Prod.ext (one_smul _ p.1) (by
    change c.rep 1 p.2 = p.2
    rw [map_one]
    rfl)
  mul_smul g h p := Prod.ext (mul_smul g h p.1) (by
    change c.rep (g * h) p.2 = c.rep g (c.rep h p.2)
    rw [map_mul]
    rfl)

instance (V : Set B) : ContinuousConstSMul c.G ↥(c.part V) where
  continuous_const_smul g := by
    refine Continuous.subtype_mk ?_ _
    fun_prop

instance (V : Set B) : ContinuousConstSMul c.G (↥(c.part V) × (Fin (m + 1) → ℂ)) where
  continuous_const_smul g :=
    ((continuous_const_smul g).comp continuous_fst).prodMk
      ((c.rep g).continuous.comp continuous_snd)

variable (V : Set B)

/-- The chart of the base over a subset. -/
def basePartMap : C(↥(c.part V), ↥V) where
  toFun x := ⟨c.toBase x.1, x.2.2⟩
  continuous_toFun := Continuous.subtype_mk
    (c.continuousOn_toBase.comp_continuous continuous_subtype_val fun x => x.2.1) _

/-- The chart of the total space lies over the chart of the base. -/
theorem toTotal_mem (p : ↥(c.part V) × (Fin (m + 1) → ℂ)) :
    c.toTotal (p.1.1, p.2) ∈ q ⁻¹' V := by
  rw [mem_preimage, c.proj_toTotal _ p.1.2.1]
  exact p.1.2.2

/-- The chart of the total space over a subset. -/
def totalPartMap : C(↥(c.part V) × (Fin (m + 1) → ℂ), ↥(q ⁻¹' V)) where
  toFun p := ⟨c.toTotal (p.1.1, p.2), c.toTotal_mem V p⟩
  continuous_toFun := Continuous.subtype_mk
    (c.continuousOn_toTotal.comp_continuous (by fun_prop) fun p => ⟨p.1.2.1, trivial⟩) _

/-- The charts commute with the projections. -/
theorem overMap_totalPartMap (p : ↥(c.part V) × (Fin (m + 1) → ℂ)) :
    overMap q V (c.totalPartMap V p) = c.basePartMap V p.1 :=
  Subtype.ext (c.proj_toTotal _ p.1.2.1 _)

/-- The fibres of the chart of the base are the orbits. -/
theorem basePartMap_eq_iff (x y : ↥(c.part V)) :
    c.basePartMap V x = c.basePartMap V y ↔ ∃ g : c.G, g • x = y :=
  Subtype.ext_iff.trans ((c.toBase_eq_iff _ x.2.1 _ y.2.1).trans
    (exists_congr fun _ => ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩))

/-- The fibres of the chart of the total space are the orbits. -/
theorem totalPartMap_eq_iff (x y : ↥(c.part V) × (Fin (m + 1) → ℂ)) :
    c.totalPartMap V x = c.totalPartMap V y ↔ ∃ g : c.G, g • x = y :=
  Subtype.ext_iff.trans ((c.toTotal_eq_iff _ x.1.2.1 _ y.1.2.1 _ _).trans
    (exists_congr fun _ => ⟨fun h => Prod.ext (Subtype.ext h.1) h.2,
      fun h => ⟨congrArg (fun p => p.1.1) h, congrArg Prod.snd h⟩⟩))

variable {V}

/-- The chart of the base is open. -/
theorem isOpenMap_basePartMap (hV : IsOpen V) : IsOpenMap (c.basePartMap V) := by
  intro O hO
  have h := (c.isOpen_image_toBase (Subtype.val '' O) (fun _ ⟨x, _, hx⟩ => hx ▸ x.2.1)
    ((c.isOpen_part hV).isOpenMap_subtype_val O hO)).preimage
      (continuous_subtype_val : Continuous (Subtype.val : ↥V → B))
  convert h using 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
    exact ⟨x, hx, Subtype.ext h⟩

/-- The chart of the total space is open. -/
theorem isOpenMap_totalPartMap (hV : IsOpen V) : IsOpenMap (c.totalPartMap V) := by
  intro O hO
  have h := (c.isOpen_image_toTotal (Prod.map Subtype.val id '' O)
    (fun _ ⟨x, _, hx⟩ => hx ▸ ⟨x.1.2.1, trivial⟩)
    (((c.isOpen_part hV).isOpenMap_subtype_val.prodMap IsOpenMap.id) O hO)).preimage
      (continuous_subtype_val : Continuous (Subtype.val : ↥(q ⁻¹' V) → W))
  convert h using 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(x.1.1, x.2), ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
    exact ⟨x, hx, Subtype.ext h⟩

/-- The chart of the base is onto. -/
theorem surjective_basePartMap (hV : V ⊆ c.toBase '' c.source) :
    Function.Surjective (c.basePartMap V) := fun y => by
  obtain ⟨x, hx, h⟩ := hV y.2
  exact ⟨⟨x, hx, by rw [mem_preimage, h]; exact y.2⟩, Subtype.ext h⟩

/-- The chart of the total space is onto. -/
theorem surjective_totalPartMap (hV : V ⊆ c.toBase '' c.source) :
    Function.Surjective (c.totalPartMap V) := fun w => by
  obtain ⟨x, hx⟩ := c.surjective_basePartMap hV (overMap q V w)
  obtain ⟨v, hv⟩ := c.exists_toTotal x.1 x.2.1 w.1 (congrArg Subtype.val hx).symm
  exact ⟨(x, v), Subtype.ext hv⟩

/-- The vectors other than zero of a chart. -/
theorem preimage_totalPartMap (V : Set B) :
    c.totalPartMap V ⁻¹' (Subtype.val ⁻¹' D) = offZeroSection ↥(c.part V) m :=
  Set.ext fun p => c.mem_iff p.1.1 p.1.2.1 p.2

/-- The vectors other than zero over an open subset form an open set. -/
theorem isOpen_preimage_off (hV : IsOpen V) (hVs : V ⊆ c.toBase '' c.source) :
    IsOpen (Subtype.val ⁻¹' D : Set ↥(q ⁻¹' V)) := by
  rw [← image_preimage_eq (Subtype.val ⁻¹' D) (c.surjective_totalPartMap hVs),
    preimage_totalPartMap]
  exact c.isOpenMap_totalPartMap hV _ (isOpen_compl_singleton.preimage continuous_snd)

/-- The chart of the total space in the normed space of points and vectors. -/
theorem isOpenEmbedding_total (hV : IsOpen V) :
    Topology.IsOpenEmbedding
      (Prod.map Subtype.val id : ↥(c.part V) × (Fin (m + 1) → ℂ) → c.N × (Fin (m + 1) → ℂ)) :=
  (c.isOpen_part hV).isOpenEmbedding_subtypeVal.prodMap Topology.IsOpenEmbedding.id

/-- The action on points and vectors. -/
def totalAct (g : c.G) : c.N × (Fin (m + 1) → ℂ) →L[ℝ] c.N × (Fin (m + 1) → ℂ) :=
  (c.act g).prodMap ((c.rep g).restrictScalars ℝ)

/-- The group acts on the vectors by injective maps. -/
theorem rep_injective (g : c.G) : Function.Injective (c.rep g) :=
  Function.LeftInverse.injective (g := c.rep g⁻¹) fun v => by
    change (c.rep g⁻¹ * c.rep g) v = v
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl

variable (F : Type) [Field F] [CharZero F]

/-- Over an open subset the class of the origin of the vectors descends to the quotient. -/
theorem exists_map_totalPartMap_eq (hV : IsOpen V) (hVs : V ⊆ c.toBase '' c.source)
    (h : MapsTo (vectorPart ↥(c.part V) m) (c.totalPartMap V ⁻¹' (Subtype.val ⁻¹' D))
      ({0}ᶜ : Set (Fin (m + 1) → ℂ))) :
    ∃ u : relativeCohomology F ↥(q ⁻¹' V) F (Subtype.val ⁻¹' D) (2 * (m + 1)),
      relativeCohomology.map F F (2 * (m + 1)) (c.totalPartMap V) (mapsTo_preimage _ _) u =
        relativeCohomology.map F F (2 * (m + 1)) (vectorPart ↥(c.part V) m) h
          (originClass F m) := by
  have := Fintype.ofFinite c.G
  have hinv : ∀ g : c.G, MapsTo (translateMap c.G g)
      (c.totalPartMap V ⁻¹' (Subtype.val ⁻¹' D)) (c.totalPartMap V ⁻¹' (Subtype.val ⁻¹' D)) :=
    fun g p hp => by
      rw [preimage_totalPartMap] at hp ⊢
      exact mapsTo_linear_compl_zero (c.rep_injective g) hp
  refine exists_map_quotient_eq (L := c.totalAct) (c.isOpenEmbedding_total hV) (fun _ _ => rfl)
    (c.isOpenMap_totalPartMap hV) (c.surjective_totalPartMap hVs) (c.totalPartMap_eq_iff V)
    (c.isOpen_preimage_off hV hVs) hinv fun g => ?_
  have hr := mapsTo_linear_compl_zero (c.rep_injective g)
  have h₁ : MapsTo ((c.rep g : C(Fin (m + 1) → ℂ, Fin (m + 1) → ℂ)).comp
      (vectorPart ↥(c.part V) m)) (c.totalPartMap V ⁻¹' (Subtype.val ⁻¹' D))
      ({0}ᶜ : Set (Fin (m + 1) → ℂ)) := hr.comp h
  refine (relativeCohomology.map_map F F (2 * (m + 1)) (vectorPart ↥(c.part V) m)
    (translateMap c.G g) h (hinv g) _ h₁).trans ?_
  exact (relativeCohomology.map_map F F (2 * (m + 1)) _ (vectorPart ↥(c.part V) m) hr h _
    h₁).symm.trans (congrArg _ (map_linear_eq F (c.rep_injective g) hr (originClass F m)))

/-- A fibre of a chart, as a map to the part over a subset. -/
def fibrePart (V : Set B) (x : ↥(c.part V)) : C(Fin (m + 1) → ℂ, ↥(q ⁻¹' V)) :=
  (c.totalPartMap V).comp ⟨fun v => (x, v), by fun_prop⟩

/-- A fibre respects the vectors other than zero. -/
theorem mapsTo_fibrePart (x : ↥(c.part V)) :
    MapsTo (c.fibrePart V x) ({0}ᶜ : Set (Fin (m + 1) → ℂ)) (Subtype.val ⁻¹' D) :=
  fun v hv => (c.mem_iff x.1 x.2.1 v).2 hv

variable {F}

omit [CharZero F] in
/-- A class which descends from the class of the origin restricts to it on the fibres. -/
theorem map_fibrePart_eq
    {h : MapsTo (vectorPart ↥(c.part V) m) (c.totalPartMap V ⁻¹' (Subtype.val ⁻¹' D))
      ({0}ᶜ : Set (Fin (m + 1) → ℂ))}
    {u : relativeCohomology F ↥(q ⁻¹' V) F (Subtype.val ⁻¹' D) (2 * (m + 1))}
    (hu : relativeCohomology.map F F (2 * (m + 1)) (c.totalPartMap V) (mapsTo_preimage _ _) u =
      relativeCohomology.map F F (2 * (m + 1)) (vectorPart ↥(c.part V) m) h (originClass F m))
    (x : ↥(c.part V)) :
    relativeCohomology.map F F (2 * (m + 1)) (c.fibrePart V x) (c.mapsTo_fibrePart x) u =
      originClass F m := by
  let j : C(Fin (m + 1) → ℂ, ↥(c.part V) × (Fin (m + 1) → ℂ)) := ⟨fun v => (x, v), by fun_prop⟩
  have hj : MapsTo j ({0}ᶜ : Set (Fin (m + 1) → ℂ)) (c.totalPartMap V ⁻¹' (Subtype.val ⁻¹' D)) :=
    c.mapsTo_fibrePart x
  have hid : MapsTo (ContinuousMap.id (Fin (m + 1) → ℂ)) ({0}ᶜ : Set (Fin (m + 1) → ℂ))
    ({0}ᶜ : Set (Fin (m + 1) → ℂ)) := fun _ h => h
  refine (relativeCohomology.map_map F F (2 * (m + 1)) (c.totalPartMap V) j
    (mapsTo_preimage _ _) hj u _).symm.trans ((congrArg _ hu).trans
      ((relativeCohomology.map_map F F (2 * (m + 1)) (vectorPart ↥(c.part V) m) j h hj _
        hid).trans ?_))
  exact LinearMap.congr_fun (relativeCohomology.map_id F F _ _ hid) _

/-- The product with a class which descends from the class of the origin is an isomorphism. -/
theorem hasThomIso_part (hV : IsOpen V) (hVs : V ⊆ c.toBase '' c.source)
    {h : MapsTo (vectorPart ↥(c.part V) m) (c.totalPartMap V ⁻¹' (Subtype.val ⁻¹' D))
      ({0}ᶜ : Set (Fin (m + 1) → ℂ))}
    (η : relativeCocycles F ↥(q ⁻¹' V) F (Subtype.val ⁻¹' D) (2 * m + 1 + 1))
    (hη : relativeCohomology.map F F (2 * (m + 1)) (c.totalPartMap V) (mapsTo_preimage _ _)
        (Submodule.Quotient.mk η) =
      relativeCohomology.map F F (2 * (m + 1)) (vectorPart ↥(c.part V) m) h (originClass F m)) :
    HasThomIso (overMap q V) η := by
  have := Fintype.ofFinite c.G
  refine HasThomIso.of_linear_quotient (q' := basePart ↥(c.part V) m)
    (η' := relativeCocycleMap F F (2 * m + 1 + 1) (c.totalPartMap V) (mapsTo_preimage _ _) η)
    (ι' := Prod.map Subtype.val id) (L' := c.totalAct)
    (c.isOpen_part hV).isOpenEmbedding_subtypeVal (fun _ _ => rfl) (c.isOpenMap_basePartMap hV)
    (c.surjective_basePartMap hVs) (c.basePartMap_eq_iff V) (c.isOpenEmbedding_total hV)
    (fun _ _ => rfl) (c.isOpenMap_totalPartMap hV) (c.surjective_totalPartMap hVs)
    (c.totalPartMap_eq_iff V) (c.isOpen_preimage_off hV hVs)
    (ContinuousMap.ext (c.overMap_totalPartMap V)) (fun _ _ => rfl) rfl ?_
  exact hasThomIso_trivial_of_eq (c.preimage_totalPartMap V) _ hη

variable (F) in
/-- **The local Thom isomorphism.** -/
theorem exists_hasThomIso (hV : IsOpen V) (hVs : V ⊆ c.toBase '' c.source) :
    ∃ η : relativeCocycles F ↥(q ⁻¹' V) F (Subtype.val ⁻¹' D) (2 * m + 1 + 1),
      HasThomIso (overMap q V) η ∧ ∀ x : ↥(c.part V),
        relativeCohomology.map F F (2 * (m + 1)) (c.fibrePart V x) (c.mapsTo_fibrePart x)
          (Submodule.Quotient.mk η) = originClass F m := by
  have h : MapsTo (vectorPart ↥(c.part V) m) (c.totalPartMap V ⁻¹' (Subtype.val ⁻¹' D))
      ({0}ᶜ : Set (Fin (m + 1) → ℂ)) := fun p hp => by
    rw [preimage_totalPartMap] at hp
    exact hp
  obtain ⟨u, hu⟩ := c.exists_map_totalPartMap_eq F hV hVs h
  obtain ⟨η, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  exact ⟨η, c.hasThomIso_part hV hVs η hu, c.map_fibrePart_eq hu⟩

end OrbiChart

end OpenCochains
