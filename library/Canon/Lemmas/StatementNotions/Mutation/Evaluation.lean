/-
A field theory on dotted cobordisms over a ring of characteristic two in which the square of a
dot is a free parameter.
-/
import Canon.Lemmas.BarNatan.DeformedMatrix
import Canon.Lemmas.BarNatan.DottedNeck

/-!
# Evaluating dotted cobordisms with a free three-dotted sphere

Let `R` be a commutative ring with `2 = 0` and `u` a unit.  On `R[Y]/(Y²)`, with counit `Y ↦ 1`
and `1 ↦ 0`, let a dot act as `Y + u`.  Then two dots act as `u²`, a tube is the sum of its two
cuttings, and the matrices are multiplicative under gluing.  A component of genus `g` with `d`
dots and `m` marks has the factor `2 ^ g u ^ d` times `1` when `g + m = 1`, times `d / u` when
`g + m = 0`, and times `0` otherwise.

## Main results

* `KhovanovB.Wehrli.dotEntry`: the matrix entries.
* `KhovanovB.Wehrli.dotEntry_comp`, `dotEntry_id`: functoriality.
* `KhovanovB.Wehrli.dotEntry_neck_comp`: neck cutting.
-/

open Finset BarNatan BarNatan.Cobordism

namespace KhovanovB.Wehrli

variable {R : Type*} [CommRing R] (u : Rˣ) {O O' O'' : Smoothing 0}

/-- The factor of a component of genus `g` with `d` dots and `m` marks. -/
def dotValue (g d m : ℕ) : R :=
  2 ^ g * (u : R) ^ d * loadValue ((d : R) * ((u⁻¹ : Rˣ) : R)) (g + m)

/-- The matrix entry of a dotted cobordism between collections of circles. -/
def dotEntry (C : DottedCobordism O O') (S : Finset O.Loop) (S' : Finset O'.Loop) : R :=
  (∏ r ∈ univ.image C.toCobordism.cls,
      dotValue u (r.sup C.genus) (r.sup C.dots) (markCount S S' r)) *
    (C.closed.map fun c => dotValue u c.1 c.2 0).prod

section Glue

variable (C : DottedCobordism O O') (C' : DottedCobordism O' O'')

/-- The number of dots of a piece. -/
def pieceDots : Piece O O' O'' → ℕ
  | Sum.inl r => r.sup C.dots
  | Sum.inr r => r.sup C'.dots

/-- The dots of the pieces of a glued component are its dots. -/
theorem sum_pieceDots (z : Mid O O' O'') :
    ∑ x ∈ C.toCobordism.pieces C'.toCobordism with
        C.toCobordism.pieceLabel C'.toCobordism x = C.toCobordism.glueCls C'.toCobordism z,
      pieceDots C C' x =
      C.glueDots C' (C.toCobordism.glueCls C'.toCobordism z) := by
  rw [filter_pieces, sum_disjSum]
  rfl

/-- The product of two entries, by the loads of the pieces. -/
theorem dotEntry_mul (S : Finset O.Loop) (S' : Finset O'.Loop) (S'' : Finset O''.Loop) :
    dotEntry u C S S' * dotEntry u C' S' S'' =
      (C.closed.map fun c => dotValue u c.1 c.2 0).prod *
        (C'.closed.map fun c => dotValue u c.1 c.2 0).prod *
        (∏ x ∈ C.toCobordism.pieces C'.toCobordism,
          (2 : R) ^ C.toCobordism.pieceGenus C'.toCobordism x * (u : R) ^ pieceDots C C' x) *
        ∏ x ∈ C.toCobordism.pieces C'.toCobordism,
          loadValue ((pieceDots C C' x : R) * ((u⁻¹ : Rˣ) : R))
            (markLoad (C.toCobordism.lowEnd O'') (C'.toCobordism.upEnd O)
              (fun x => C.toCobordism.pieceGenus C'.toCobordism x + pieceMarks O' S S'' x)
              univ S' x) := by
  rw [dotEntry, dotEntry, pieces, prod_disjSum, prod_disjSum]
  have e1 : ∀ r ∈ univ.image C.toCobordism.cls,
      dotValue u (r.sup C.genus) (r.sup C.dots) (markCount S S' r) =
        (2 : R) ^ C.toCobordism.pieceGenus C'.toCobordism (Sum.inl r) *
          (u : R) ^ pieceDots C C' (Sum.inl r) *
        loadValue ((pieceDots C C' (Sum.inl r) : R) * ((u⁻¹ : Rˣ) : R))
          (markLoad (C.toCobordism.lowEnd O'') (C'.toCobordism.upEnd O)
            (fun x => C.toCobordism.pieceGenus C'.toCobordism x + pieceMarks O' S S'' x)
            univ S' (Sum.inl r)) := fun r hr => by
    rw [C.toCobordism.markLoad_inl C'.toCobordism S S' S'' hr]
    rfl
  have e2 : ∀ r ∈ univ.image C'.toCobordism.cls,
      dotValue u (r.sup C'.genus) (r.sup C'.dots) (markCount S' S'' r) =
        (2 : R) ^ C.toCobordism.pieceGenus C'.toCobordism (Sum.inr r) *
          (u : R) ^ pieceDots C C' (Sum.inr r) *
        loadValue ((pieceDots C C' (Sum.inr r) : R) * ((u⁻¹ : Rˣ) : R))
          (markLoad (C.toCobordism.lowEnd O'') (C'.toCobordism.upEnd O)
            (fun x => C.toCobordism.pieceGenus C'.toCobordism x + pieceMarks O' S S'' x)
            univ S' (Sum.inr r)) := fun r hr => by
    rw [C.toCobordism.markLoad_inr C'.toCobordism S S' S'' hr]
    rfl
  rw [prod_congr rfl e1, prod_congr rfl e2]
  simp only [prod_mul_distrib]
  ring

/-- The sum over the middle states, by glued components. -/
theorem sum_dotEntry_mul (S : Finset O.Loop) (S'' : Finset O''.Loop) :
    ∑ S' : Finset O'.Loop, dotEntry u C S S' * dotEntry u C' S' S'' =
      (C.closed.map fun c => dotValue u c.1 c.2 0).prod *
        (C'.closed.map fun c => dotValue u c.1 c.2 0).prod *
        ∏ K ∈ univ.image (C.toCobordism.glueCls C'.toCobordism),
          dotValue u (C.toCobordism.glueGenus C'.toCobordism K) (C.glueDots C' K)
            (stackMarks O' S S'' K) := by
  obtain ⟨γ, hγ, hW⟩ := C.toCobordism.exists_markSum_pieces C'.toCobordism
  rw [sum_congr rfl fun S' _ => dotEntry_mul u C C' S S' S'', ← mul_sum, ← powerset_univ,
    sum_loadValue_eq (C.toCobordism.pieceLabel C'.toCobordism) univ
      (C.toCobordism.pieces C'.toCobordism) (C.toCobordism.lowEnd O'') (C'.toCobordism.upEnd O)
        γ hW,
    ← prod_fiberwise_of_maps_to (g := C.toCobordism.pieceLabel C'.toCobordism)
      (t := (C.toCobordism.pieces C'.toCobordism).image
        (C.toCobordism.pieceLabel C'.toCobordism))
      (fun x hx => mem_image_of_mem _ hx)
      (fun x => (2 : R) ^ C.toCobordism.pieceGenus C'.toCobordism x *
        (u : R) ^ pieceDots C C' x),
    mul_assoc, ← prod_mul_distrib]
  rw [image_pieceLabel] at hγ ⊢
  congr 1
  refine prod_congr rfl fun K hK => ?_
  obtain ⟨z, -, rfl⟩ := mem_image.1 hK
  have hg := C.toCobordism.glueGenus_eq_sum_add C'.toCobordism z (γ _) (hγ _ hK)
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, sum_pieceDots, sum_add_distrib,
    sum_pieceMarks, ← sum_mul, ← Nat.cast_sum, sum_pieceDots, dotValue, hg, pow_add, loadValue]
  split_ifs with h1 h2 h2 h3 <;> first
    | omega
    | ring1
    | (have h : γ (C.toCobordism.glueCls C'.toCobordism z) = 0 := by omega
       rw [h, pow_zero, mul_one])

/-- The entries of a composite, by glued components. -/
theorem dotEntry_comp_eq (S : Finset O.Loop) (S'' : Finset O''.Loop) :
    dotEntry u (C.comp C') S S'' =
      (C.closed.map fun c => dotValue u c.1 c.2 0).prod *
        (C'.closed.map fun c => dotValue u c.1 c.2 0).prod *
        ∏ K ∈ univ.image (C.toCobordism.glueCls C'.toCobordism),
          dotValue u (C.toCobordism.glueGenus C'.toCobordism K) (C.glueDots C' K)
            (stackMarks O' S S'' K) := by
  have hcl : ((C.comp C').closed.map fun c => dotValue u c.1 c.2 0).prod =
      (C.closed.map fun c => dotValue u c.1 c.2 0).prod *
        (C'.closed.map fun c => dotValue u c.1 c.2 0).prod *
        ∏ K ∈ (univ.image (C.toCobordism.glueCls C'.toCobordism)).filter
            fun K => ∀ x, keepPort O' x ∉ K,
          dotValue u (C.toCobordism.glueGenus C'.toCobordism K) (C.glueDots C' K)
            (stackMarks O' S S'' K) := by
    change ((C.closed + C'.closed +
      ((univ.image (C.toCobordism.glueCls C'.toCobordism)).filter
        fun K => ∀ x, keepPort O' x ∉ K).val.map
        (fun K => (C.toCobordism.glueGenus C'.toCobordism K, C.glueDots C' K))).map
          fun c => dotValue u c.1 c.2 0).prod = _
    rw [Multiset.map_add, Multiset.map_add, Multiset.prod_add, Multiset.prod_add,
      Multiset.map_map]
    congr 1
    refine prod_congr rfl fun K hK => ?_
    rw [Function.comp_apply, stackMarks_eq_zero S S'' (mem_filter.1 hK).2]
  have hop : ∏ r ∈ univ.image (C.comp C').toCobordism.cls,
      dotValue u (r.sup (C.comp C').genus) (r.sup (C.comp C').dots) (markCount S S'' r) =
        ∏ K ∈ (univ.image (C.toCobordism.glueCls C'.toCobordism)).filter
            fun K => ¬ ∀ x, keepPort O' x ∉ K,
          dotValue u (C.toCobordism.glueGenus C'.toCobordism K) (C.glueDots C' K)
            (stackMarks O' S S'' K) := by
    rw [DottedCobordism.toCobordism_comp, image_cls_comp,
      prod_image fun K₁ h₁ K₂ h₂ h => C.toCobordism.keptPorts_injOn C'.toCobordism h₁ h₂ h]
    refine prod_congr rfl fun K hK => ?_
    simp only [mem_image, mem_univ, true_and, mem_filter, not_forall, not_not] at hK
    obtain ⟨⟨z, rfl⟩, x, hx⟩ := hK
    have hd : (keptPorts O' (C.toCobordism.glueCls C'.toCobordism z)).sup (C.comp C').dots =
        C.glueDots C' (C.toCobordism.glueCls C'.toCobordism z) := by
      have hc : ∀ y ∈ keptPorts O' (C.toCobordism.glueCls C'.toCobordism z),
          (C.comp C').dots y = C.glueDots C' (C.toCobordism.glueCls C'.toCobordism z) := by
        intro y hy
        rw [keptPorts, mem_filter, mem_glueCls] at hy
        change C.glueDots C' (C.toCobordism.glueCls C'.toCobordism (keepPort O' y)) = _
        rw [(C.toCobordism.glueCls_eq_iff C'.toCobordism).2 hy.2]
      refine le_antisymm (Finset.sup_le fun y hy => (hc y hy).le) ?_
      have hx' : x ∈ keptPorts O' (C.toCobordism.glueCls C'.toCobordism z) := by
        rw [keptPorts, mem_filter]
        exact ⟨mem_univ _, hx⟩
      exact (hc x hx').ge.trans (Finset.le_sup hx')
    rw [hd, markCount_keptPorts,
      show (C.comp C').genus = (C.toCobordism.comp C'.toCobordism).genus from rfl,
      C.toCobordism.sup_genus_keptPorts C'.toCobordism hx]
  rw [dotEntry, hcl, hop,
    ← prod_filter_mul_prod_filter_not (univ.image (C.toCobordism.glueCls C'.toCobordism))
      (fun K => ∀ x, keepPort O' x ∉ K)]
  ring

/-- The matrix of a composite is the product of the matrices. -/
theorem dotEntry_comp (S : Finset O.Loop) (S'' : Finset O''.Loop) :
    dotEntry u (C.comp C') S S'' =
      ∑ S' : Finset O'.Loop, dotEntry u C S S' * dotEntry u C' S' S'' := by
  rw [dotEntry_comp_eq, sum_dotEntry_mul]

end Glue

/-- On cobordisms without dots the matrices are Khovanov's. -/
theorem dotEntry_ofCobordism (C : Cobordism O O') (S : Finset O.Loop) (S' : Finset O'.Loop) :
    dotEntry u (DottedCobordism.ofCobordism C) S S' = (C.khovanovEntry S S' : R) := by
  have h : ∀ g m, dotValue u g 0 m = (markFactor g m : R) := by
    intro g m
    unfold dotValue loadValue markFactor
    split_ifs <;> simp
  have hd : ∀ r : Finset (Port O O'), r.sup (DottedCobordism.ofCobordism C).dots = 0 := fun r =>
    le_antisymm (Finset.sup_le fun _ _ => le_rfl) (Nat.zero_le _)
  rw [dotEntry, khovanovEntry, Int.cast_mul, Int.cast_prod, Int.cast_multiset_prod]
  congr 1
  · refine prod_congr ?_ fun r _ => ?_
    · rfl
    · rw [hd, h]
      rfl
  · change (((C.closed.map fun g => (g, 0))).map fun c : ℕ × ℕ => dotValue u c.1 c.2 0).prod = _
    rw [Multiset.map_map, Multiset.map_map]
    simp only [h, Function.comp_def]

/-- The matrix of a product is the identity. -/
theorem dotEntry_id (O : Smoothing 0) (S S' : Finset O.Loop) :
    dotEntry u (DottedCobordism.id O) S S' = if S = S' then 1 else 0 := by
  rw [DottedCobordism.id, dotEntry_ofCobordism, khovanovEntry_id]
  split_ifs <;> simp

/-- A closed sphere without dots makes every entry zero. -/
theorem dotEntry_eq_zero_of_mem_closed (C : DottedCobordism O O') (h : (0, 0) ∈ C.closed)
    (S : Finset O.Loop) (S' : Finset O'.Loop) : dotEntry u C S S' = 0 :=
  mul_eq_zero_of_right _ (Multiset.prod_eq_zero
    (Multiset.mem_map.2 ⟨(0, 0), h, by simp [dotValue, loadValue]⟩))

/-- One more closed component multiplies the entries by its value. -/
theorem dotEntry_addClosed (C : DottedCobordism O O') (g d : ℕ) (S : Finset O.Loop)
    (S' : Finset O'.Loop) :
    dotEntry u (C.addClosed g d) S S' = dotValue u g d 0 * dotEntry u C S S' := by
  change (∏ r ∈ univ.image C.toCobordism.cls,
      dotValue u (r.sup C.genus) (r.sup C.dots) (markCount S S' r)) *
    (((g, d) ::ₘ C.closed).map fun c => dotValue u c.1 c.2 0).prod = _
  rw [Multiset.map_cons, Multiset.prod_cons, dotEntry]
  ring

/-- The entries of a dotted cobordism given by a labelling of its ports. -/
theorem dotEntry_eq_prod_label {L : Type*} [DecidableEq L] (C : DottedCobordism O O')
    (f : Port O O' → L) (g d : L → ℕ) (hf : ∀ x y, C.rel.r x y ↔ f x = f y)
    (hg : ∀ x, C.genus x = g (f x)) (hd : ∀ x, C.dots x = d (f x)) (S : Finset O.Loop)
    (S' : Finset O'.Loop) :
    dotEntry u C S S' =
      (∏ c ∈ univ.image f, dotValue u (g c) (d c)
        (#{l ∈ S | f (Sum.inr (Sum.inl l)) = c} + #{l ∈ S'ᶜ | f (Sum.inr (Sum.inr l)) = c})) *
        (C.closed.map fun c => dotValue u c.1 c.2 0).prod := by
  have hcls : ∀ x, C.toCobordism.cls x = univ.filter fun y => f y = f x :=
    Cobordism.cls_eq_filter_of_label C.toCobordism f hf
  have himg : univ.image C.toCobordism.cls =
      (univ.image f).image fun c => univ.filter fun y => f y = c := by
    rw [image_image]
    exact image_congr fun x _ => hcls x
  rw [dotEntry, himg, prod_image]
  · congr 1
    refine prod_congr rfl fun c hc => ?_
    obtain ⟨x, -, rfl⟩ := mem_image.1 hc
    have hsup : (C.toCobordism.cls x).sup C.genus = g (f x) :=
      (C.toCobordism.sup_genus_cls x).trans (hg x)
    rw [← hcls x, DottedCobordism.sup_dots_cls, hd, hsup, markCount]
    congr 2 <;> refine congrArg card (filter_congr fun l _ => ?_) <;> rw [hcls, mem_filter] <;>
      exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  · intro c hc c' _ h
    obtain ⟨x, -, rfl⟩ := mem_image.1 hc
    have hx : x ∈ univ.filter fun y => f y = c' := by
      rw [← show (univ.filter fun y => f y = f x) = univ.filter fun y => f y = c' from h]
      exact mem_filter.2 ⟨mem_univ _, rfl⟩
    exact (mem_filter.1 hx).2

/-- The contribution of the components bounded by new loops. -/
def dotCap {n : ℕ} (lab : Fin n → Fin n) (δ : Fin n → ℕ) (U : Finset (Fin n)) : R :=
  ∏ j ∈ univ.image lab, dotValue u 0 (δ j) #{j' ∈ Uᶜ | lab j' = j}

/-- A tube is the sum of its cuttings when `2 = 0`. -/
theorem dotCap_neck (htwo : (2 : R) = 0) (U : Finset (Fin 2)) :
    dotCap u (fun _ => 0) (fun _ => 0) U =
      dotCap u id ![1, 0] U + dotCap u id ![0, 1] U := by
  have hlab : (univ : Finset (Fin 2)).image (fun _ => (0 : Fin 2)) = {0} := by decide
  fin_cases U <;> simp [dotCap, dotValue, loadValue, Fin.prod_univ_two, filter_eq', hlab,
    Finset.card_compl]
  linear_combination -(u : R) * htwo

open DottedCobordism in
/-- The entries of a cobordism made of a product and of genus-zero components bounded by new
loops, numbered through `e`. -/
theorem dotEntry_cap {n : ℕ} (e : O'.Loop ≃ O.Loop ⊕ Fin n) (lab : Fin n → Fin n)
    (δ : Fin n → ℕ) (C : DottedCobordism O O')
    (hrel : ∀ x y, C.rel.r x y ↔ capLab e lab x = capLab e lab y) (hgenus : ∀ x, C.genus x = 0)
    (hdots : ∀ x, C.dots x = Sum.elim (fun _ => 0) δ (capLab e lab x)) (hclosed : C.closed = 0)
    (S : Finset O.Loop) (T : Finset O'.Loop) :
    dotEntry u C S T =
      (∏ l : O.Loop, dotValue u 0 0 (#{l' ∈ S | l' = l} + #{m ∈ Tᶜ | e m = Sum.inl l})) *
        dotCap u lab δ (univ.filter fun j => e.symm (Sum.inr j) ∈ T) := by
  rw [dotEntry_eq_prod_label u C (capLab e lab) (fun _ => 0) (Sum.elim (fun _ => 0) δ) hrel
    hgenus hdots, hclosed, Multiset.map_zero, Multiset.prod_zero, mul_one, image_capLab,
    prod_disjSum, dotCap]
  congr 1
  · refine prod_congr rfl fun l _ => ?_
    congr 2
    · refine congrArg card (filter_congr fun l' _ => ?_)
      exact Sum.inl.injEq l' l ▸ Iff.rfl
    · refine congrArg card (filter_congr fun m _ => ?_)
      change Sum.map id lab (e m) = Sum.inl l ↔ e m = Sum.inl l
      rcases e m with l' | j' <;> simp
  · refine prod_congr rfl fun j _ => ?_
    have h1 : S.filter (fun l => capLab e lab (Sum.inr (Sum.inl l)) = Sum.inr j) = ∅ :=
      filter_eq_empty_iff.2 fun l _ h => by simp [capLab] at h
    have h2 : Tᶜ.filter (fun m => capLab e lab (Sum.inr (Sum.inr m)) = Sum.inr j) =
        ((univ.filter fun j => e.symm (Sum.inr j) ∈ T)ᶜ.filter fun j' => lab j' = j).map
          ⟨fun j' => e.symm (Sum.inr j'), fun _ _ h => Sum.inr_injective (e.symm.injective h)⟩ := by
      ext m
      simp only [mem_filter, mem_compl, mem_map, mem_univ, true_and]
      refine ⟨fun ⟨hm, h⟩ => ?_, ?_⟩
      · rcases hem : e m with l | j'
        · simp [capLab, hem] at h
        · have hm' : e.symm (Sum.inr j') = m := by rw [← hem, e.symm_apply_apply]
          exact ⟨j', ⟨by rwa [hm'], by simpa [capLab, hem] using h⟩, hm'⟩
      · rintro ⟨j', ⟨hj', hσ⟩, rfl⟩
        refine ⟨hj', ?_⟩
        change Sum.map id lab (e (e.symm (Sum.inr j'))) = Sum.inr j
        rw [e.apply_symm_apply]
        exact congrArg Sum.inr hσ
    change dotValue u 0 (δ j) _ = _
    rw [h1, h2, card_empty, zero_add, card_map]

open DottedCobordism in
/-- Neck cutting for the entries. -/
theorem dotEntry_neck_comp (htwo : (2 : R) = 0) (D : DottedCobordism (O.addLoops 2) O')
    (S : Finset O.Loop) (S' : Finset O'.Loop) :
    dotEntry u ((neck O).comp D) S S' =
      dotEntry u ((caps O ![1, 0]).comp D) S S' + dotEntry u ((caps O ![0, 1]).comp D) S S' := by
  rw [dotEntry_comp, dotEntry_comp, dotEntry_comp, ← sum_add_distrib]
  refine sum_congr rfl fun T _ => ?_
  rw [← add_mul]
  congr 1
  let e : (O.addLoops 2).Loop ≃ O.Loop ⊕ Fin 2 := Equiv.refl _
  rw [dotEntry_cap u (O' := O.addLoops 2) e (fun _ => 0) (fun _ => 0) (neck O) (capLabel_eq_iff _)
      (fun x => ?_) (fun x => ?_) (Multiset.map_zero _),
    dotEntry_cap u (O' := O.addLoops 2) e id ![1, 0] _ (capLabel_eq_iff _) (fun _ => rfl)
      (capDots_eq _) rfl,
    dotEntry_cap u (O' := O.addLoops 2) e id ![0, 1] _ (capLabel_eq_iff _) (fun _ => rfl)
      (capDots_eq _) rfl, ← mul_add, dotCap_neck u htwo]
  · rcases x with i | l | m
    · exact i.elim0
    · rfl
    · change Sum.elim (fun _ => 0) (fun _ => 0) (O.splitLoop m) = 0
      rcases O.splitLoop m with l | j <;> rfl
  · rcases x with i | l | m
    · exact i.elim0
    · rfl
    · change (0 : ℕ) =
        Sum.elim (fun _ => 0) (fun _ => 0) (Sum.map id (fun _ => 0) (O.splitLoop m))
      rcases O.splitLoop m with l | j <;> rfl

end KhovanovB.Wehrli
