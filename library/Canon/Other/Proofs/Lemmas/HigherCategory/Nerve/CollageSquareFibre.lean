import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.CollagePartVertical

/-!
# The parts of fibres given by a square of full subcategories

In a commutative square whose vertical functors are full, faithful and injective on objects, the
fibres of the top functor are the parts, in the image of the source, of the fibres of the bottom
one, and they are final among the objects of the part if they are among all objects on top.
-/

open CategoryTheory Limits Opposite Simplicial

namespace Canon.FunctorCollage

variable {C B C' B' : Type} [SmallCategory C] [SmallCategory B] [SmallCategory C']
  [SmallCategory B'] {q : C ⥤ B} {q' : C' ⥤ B'} {f : C ⥤ C'} {g : B ⥤ B'}

theorem map_square_comp (h : f ⋙ q' = q ⋙ g) {c d : C} (w : c ⟶ d) {b : B} (u : q.obj d ⟶ b) :
    q'.map (f.map w) ≫ eqToHom (Functor.congr_obj h d) ≫ g.map u =
      eqToHom (Functor.congr_obj h c) ≫ g.map (q.map w ≫ u) := by
  rw [← Functor.comp_map, Functor.congr_hom h w, g.map_comp]
  simp

/-- The objects over a point of the top, over its image. -/
def squareComma (h : f ⋙ q' = q ⋙ g) (b : B) :
    CostructuredArrow q b ⥤ CostructuredArrow q' (g.obj b) where
  obj x := CostructuredArrow.mk (Y := f.obj x.left)
    ((eqToHom (Functor.congr_obj h x.left) ≫ g.map x.hom : q'.obj (f.obj x.left) ⟶ g.obj b))
  map {x y} u := CostructuredArrow.homMk (f.map u.left)
    ((map_square_comp h u.left y.hom).trans (by rw [CostructuredArrow.w u]; rfl))

theorem faithful_squareComma (h : f ⋙ q' = q ⋙ g) (b : B) [f.Faithful] :
    (squareComma h b).Faithful :=
  ⟨fun e ↦ CostructuredArrow.hom_ext _ _ (f.map_injective (congrArg (fun a ↦ a.left) e))⟩

theorem full_squareComma (h : f ⋙ q' = q ⋙ g) (b : B) [f.Full] [g.Faithful] :
    (squareComma h b).Full := by
  refine ⟨fun {x y} v ↦ ?_⟩
  obtain ⟨w, hw⟩ := f.map_surjective (show f.obj x.left ⟶ f.obj y.left from v.left)
  have hv : q'.map (f.map w) ≫ eqToHom (Functor.congr_obj h y.left) ≫ g.map y.hom =
      eqToHom (Functor.congr_obj h x.left) ≫ g.map x.hom := by
    rw [hw]
    exact CostructuredArrow.w v
  rw [map_square_comp h w, cancel_epi] at hv
  exact ⟨CostructuredArrow.homMk w (g.map_injective hv), CostructuredArrow.hom_ext _ _ hw⟩

variable {PC : ObjectProperty C'} {b : B}

/-- The fibre of the top as the part of the fibre of the bottom. -/
def squareFibre (h : f ⋙ q' = q ⋙ g) (hPC : ∀ c, PC (f.obj c)) (b : B) :
    (fibreArrows q b).FullSubcategory ⥤ (partFibre q' PC (g.obj b)).FullSubcategory where
  obj x := ⟨(squareComma h b).obj x.obj, hPC _, by
    obtain ⟨e, e'⟩ := x.property
    refine ⟨(Functor.congr_obj h x.obj.left).trans (congrArg g.obj e), ?_⟩
    show eqToHom _ ≫ g.map x.obj.hom = eqToHom _
    rw [e', eqToHom_map, eqToHom_trans]⟩
  map u := ObjectProperty.homMk ((squareComma h b).map u.hom)

theorem isEquivalence_squareFibre [f.Full] [f.Faithful] [g.Faithful]
    (hg : Function.Injective g.obj) (h : f ⋙ q' = q ⋙ g) (hPC : ∀ c, PC (f.obj c))
    (hPC' : ∀ c', PC c' → c' ∈ Set.range f.obj) (b : B) :
    (squareFibre h hPC b).IsEquivalence where
  faithful := ⟨fun e ↦ ObjectProperty.hom_ext _
    ((faithful_squareComma h b).map_injective (congrArg (fun a ↦ a.hom) e))⟩
  full := ⟨fun v ↦ by
    have := full_squareComma h b
    exact ⟨ObjectProperty.homMk ((squareComma h b).preimage v.hom),
      ObjectProperty.hom_ext _ ((squareComma h b).map_preimage v.hom)⟩⟩
  essSurj := ⟨fun ⟨x, hx, e, e'⟩ ↦ by
    obtain ⟨c, hc⟩ := hPC' x.left hx
    have hqc : q.obj c = b := hg ((Functor.congr_obj h c).symm.trans
      ((congrArg q'.obj hc).trans e))
    refine ⟨⟨CostructuredArrow.mk (eqToHom hqc), hqc, rfl⟩, ⟨ObjectProperty.isoMk _
      (CostructuredArrow.isoMk (eqToIso hc) ?_)⟩⟩
    show q'.map (eqToHom hc) ≫ x.hom = eqToHom _ ≫ g.map (eqToHom hqc)
    rw [e', eqToHom_map, eqToHom_map, eqToHom_trans, eqToHom_trans]⟩

/-- A part of a fibre of the bottom has a weakly contractible nerve if the fibre of the top has. -/
theorem isWeakEquivalence_partFibre_of_square [f.Full] [f.Faithful] [g.Faithful]
    (hg : Function.Injective g.obj) (h : f ⋙ q' = q ⋙ g) (hPC : ∀ c, PC (f.obj c))
    (hPC' : ∀ c', PC c' → c' ∈ Set.range f.obj)
    (hb : IsWeakEquivalence (terminal.from (nerve (fibreArrows q b).FullSubcategory))) :
    IsWeakEquivalence (terminal.from (nerve (partFibre q' PC (g.obj b)).FullSubcategory)) := by
  have := isEquivalence_squareFibre hg h hPC hPC' b
  exact isWeakEquivalence_terminalFrom_nerve_of_isEquivalence (squareFibre h hPC b).inv hb

/-- A part of a fibre of the bottom is final among the objects of the part if the fibre of the top
is. -/
theorem isWeakEquivalence_partFibre_under_of_square [f.Full] [f.Faithful] [g.Full] [g.Faithful]
    (hg : Function.Injective g.obj) (h : f ⋙ q' = q ⋙ g) (hPC : ∀ c, PC (f.obj c))
    (hPC' : ∀ c', PC c' → c' ∈ Set.range f.obj)
    (hb : ∀ x : CostructuredArrow q b,
      IsWeakEquivalence (terminal.from (nerve (StructuredArrow x (fibreArrows q b).ι))))
    (x : CostructuredArrow q' (g.obj b)) (hx : PC x.left) :
    IsWeakEquivalence
      (terminal.from (nerve (StructuredArrow x (partFibre q' PC (g.obj b)).ι))) := by
  obtain ⟨c, hc⟩ := hPC' x.left hx
  let u : q.obj c ⟶ b := g.preimage
    (eqToHom ((Functor.congr_obj h c).symm.trans (congrArg q'.obj hc)) ≫ x.hom)
  let x₀ : CostructuredArrow q b := CostructuredArrow.mk u
  let i : x ≅ (squareComma h b).obj x₀ := CostructuredArrow.isoMk (eqToIso hc.symm) (by
    show q'.map (eqToHom hc.symm) ≫ eqToHom _ ≫ g.map u = x.hom
    rw [g.map_preimage, eqToHom_map, eqToHom_trans_assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp])
  have := isEquivalence_squareFibre hg h hPC hPC' b
  have := faithful_squareComma h b
  have := full_squareComma h b
  let β : (fibreArrows q b).ι ⋙ squareComma h b ≅
      squareFibre h hPC b ⋙ (partFibre q' PC (g.obj b)).ι :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
      (Category.comp_id _).trans (Category.id_comp _).symm
  let Φ := StructuredArrow.map₂ (F := squareFibre h hPC b) (G := squareComma h b) (L := x₀)
    (L' := x) i.hom β.hom
  have : Φ.IsEquivalence := StructuredArrow.isEquivalenceMap₂ _ _
  exact isWeakEquivalence_terminalFrom_nerve_of_isEquivalence Φ.inv (hb x₀)

end Canon.FunctorCollage
